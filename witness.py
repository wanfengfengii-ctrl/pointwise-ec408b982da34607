"""witness — 磨损写头校准带写入/读回库。

成品格式见 FORMAT.md。要点：

* 源带像：``WT01`` | u16 行数 | 每行 16B i16 原样 | u32 CRC32（覆盖前文），
  整数小端。
* 带上每行 32B = 16 个小端 u16 字。每字用扩展 Hamming [16,11,4] 码的
  陪集嵌入 11 bit 载荷（低 8 bit 为一个原样字节，高 3 bit 为行级校验位）。
  写端知道每字至多 3 个固位（locks），在码的核空间里选解，使固位取固值。
* 行级校验：16 个字的 11 bit 载荷 u_w 在 GF(2^11) 上满足
  ⊕ beta^slot_w · u_w = 0。读端不知固位图，凭该校验定位并纠正任意
  单比特错读，取回 16B 原样。
"""

import struct as _struct
import zlib as _zlib
from math import gcd as _gcd

__all__ = ["pack", "read_line"]

MAGIC = b"WT01"
MAX_LINES = 16384

# --------------------------------------------------------------------------
# GF(2^11)，本原多项式 x^11 + x^2 + 1，beta = 2（即元素 x）。
# --------------------------------------------------------------------------
_POLY = 0x805  # x^11 + x^2 + 1
_EXP = [0] * 4094  # _EXP[i] = beta^i，周期双份以避免取模
_LOG = [0] * 2048  # _LOG[v] = i（v 非零）


def _build_field():
    x = 1
    for i in range(2047):
        _EXP[i] = x
        _LOG[x] = i
        x <<= 1
        if x & 0x800:
            x ^= _POLY
    assert x == 1 and len(set(_EXP[:2047])) == 2047, "polynomial not primitive"
    for i in range(2047, 4094):
        _EXP[i] = _EXP[i - 2047]


_build_field()

# --------------------------------------------------------------------------
# 扩展 Hamming [16,11,4] 码 = RM(1,4) 的对偶。
# 校验矩阵 H_eh 的 16 列为 (1, t)，t = 0..15；其行即核（RM(1,4)）基：
#   _KCOLS = (全1, t 的 bit0..bit3)。
# 生成阵 G 取“自由位” FREE 上为单位阵的形式：对自由位 f，
#   行 f：bit f = 1，bit0 = 1^parity(f)，bit1/bit2/bit4/bit8 = f 的 bit0..3。
# --------------------------------------------------------------------------
_FREE = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
_KCOLS = (0xFFFF, 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00)


def _build_code():
    grows = []
    for f in _FREE:
        par = bin(f).count("1") & 1
        row = (1 << f) | ((par ^ 1) << 0)
        if f & 1:
            row |= 1 << 1
        if f & 2:
            row |= 1 << 2
        if f & 4:
            row |= 1 << 4
        if f & 8:
            row |= 1 << 8
        grows.append(row)
    gcols = []
    for j in range(16):
        if j in _FREE:
            gcols.append(1 << _FREE.index(j))
            continue
        col = 0
        if j == 0:
            for r, f in enumerate(_FREE):
                col |= (((bin(f).count("1") & 1) ^ 1) << r)
        else:  # j in (1, 2, 4, 8)
            k = j.bit_length() - 1
            for r, f in enumerate(_FREE):
                col |= (((f >> k) & 1) << r)
        gcols.append(col)
    return grows, gcols


_GROWS, _GCOLS = _build_code()

# 核空间向量表：_KZ[z] = z 对 _KCOLS 的组合（16 bit 字）
_KZ = [0] * 32
for _z in range(1, 32):
    _l = _z & -_z
    _KZ[_z] = _KZ[_z ^ _l] ^ _KCOLS[_l.bit_length() - 1]

# 编码右逆表：_RU[u] 把 11 bit 载荷 u 摆到自由位上（G * _RU[u] == u）
_RU = [0] * 2048
for _u in range(1, 2048):
    _l = _u & -_u
    _RU[_u] = _RU[_u ^ _l] | (1 << _FREE[_l.bit_length() - 1])

# 解码表：_GU[c] = G * c（11 bit 载荷）
_GU = [0] * 65536
for _c in range(1, 65536):
    _l = _c & -_c
    _GU[_c] = _GU[_c ^ _l] ^ _GCOLS[_l.bit_length() - 1]


def _build_zmap():
    """对每对 (固位掩码, 目标值)（掩码至多 3 位）给出核空间系数 z，
    使 _KZ[z] 在掩码位上等于目标值。RM(1,4) 任意至多 3 行独立，必有解。"""
    masks = [0]
    for a in range(16):
        masks.append(1 << a)
        for b in range(a + 1, 16):
            masks.append((1 << a) | (1 << b))
            for c in range(b + 1, 16):
                masks.append((1 << a) | (1 << b) | (1 << c))
    zmap = {}
    for smask in masks:
        sub = smask
        while True:
            key = (smask << 16) | sub
            for z in range(32):
                if _KZ[z] & smask == sub:
                    zmap[key] = z
                    break
            else:
                raise AssertionError("defect pattern unsolvable")
            if sub == 0:
                break
            sub = (sub - 1) & smask
    return zmap


_ZMAP = _build_zmap()


def _gf2_rank(vecs):
    basis = {}
    for c in vecs:
        v = c
        while v:
            b = v.bit_length() - 1
            if b in basis:
                v ^= basis[b]
            else:
                break
        if v:
            basis[v.bit_length() - 1] = v
    return len(basis)


def _build_slots():
    """行级校验时隙 slot_w = c*w (mod 2047)：要求
    (a) 任意两字的 (slot, G 列) 不产生同一校验值（译码可唯一确定错字错值）；
    (b) {beta^(slot_w + k) : w, k in 8..10} 张成 GF(2^11)（编码可解任意校验）。
    确定性搜索最小的 c。"""
    ratlogs = set()
    for d in _GCOLS:
        for e in _GCOLS:
            if d != e:
                ratlogs.add((_LOG[d] - _LOG[e]) % 2047)
    c = 0
    while True:
        c += 1
        if _gcd(c, 2047) != 1:
            continue
        diffs = set((c * k) % 2047 for k in range(-15, 16) if k)
        if diffs & ratlogs:
            continue
        slots = tuple((c * w) % 2047 for w in range(16))
        vecs = [_EXP[slots[w] + k] for w in range(16) for k in (8, 9, 10)]
        if _gf2_rank(vecs) != 11:
            continue
        return slots


_SLOTS = _build_slots()


def _build_psolve():
    """行级校验求解表。48 个校验位（每字 3 bit，位于载荷 bit8..10）对
    校验和 S = ⊕ beta^slot_w · u_w 的作用列为 11 bit 向量；
    高斯消元得右逆：_PSOLVE[k] 为产生单位向量 e_k 的 48 bit 组合。"""
    cols = []
    for w in range(16):
        for j in range(3):
            cols.append(_EXP[_SLOTS[w] + 8 + j])
    piv = {}  # 主元 bit -> [值, 48 bit 组合]
    for idx, c in enumerate(cols):
        v, m = c, 1 << idx
        for b in list(piv):  # 消去 v 中全部已有主元位
            if (v >> b) & 1:
                v ^= piv[b][0]
                m ^= piv[b][1]
        if v:
            b = v.bit_length() - 1
            for b2 in piv:
                if (piv[b2][0] >> b) & 1:
                    piv[b2][0] ^= v
                    piv[b2][1] ^= m
            piv[b] = [v, m]
    assert len(piv) == 11, "parity columns not full rank"
    psolve = [0] * 11
    for b, (v, m) in piv.items():
        assert v == (1 << b)
        psolve[b] = m
    return psolve


_PSOLVE = _build_psolve()


def _build_errmap():
    """单错译码表：校验值 beta^slot_w · delta -> (错字 w, 错值 delta)，
    delta 取遍 G 的 16 个列。时隙条件保证 256 项互不相同。"""
    errmap = {}
    for w in range(16):
        sw = _SLOTS[w]
        for d in _GCOLS:
            key = _EXP[sw + _LOG[d]]
            assert key not in errmap, "slot collision"
            errmap[key] = (w, d)
    assert len(errmap) == 256
    return errmap


_ERRMAP = _build_errmap()

# 导入时自检：生成行确在 RM(1,4) 校验下为零；RU/GU 互逆；核向量被 GU 湮灭。
for _g in _GROWS:
    for _kc in _KCOLS:
        assert bin(_g & _kc).count("1") % 2 == 0
for _u in range(2048):
    assert _GU[_RU[_u]] == _u
for _z in range(32):
    assert _GU[_KZ[_z]] == 0


def _solve_z(mask, resid):
    for z in range(32):
        if _KZ[z] & mask == resid:
            return z
    raise ValueError("locks cannot be satisfied")


def _encode_line(data16, pairs):
    """16B 原样 + 16 对 (固位掩码, 固值) -> 32B 行。"""
    u = list(data16)
    s = 0
    for w in range(16):
        uw = u[w]
        if uw:
            s ^= _EXP[_SLOTS[w] + _LOG[uw]]
    p = 0
    while s:
        lsb = s & -s
        p ^= _PSOLVE[lsb.bit_length() - 1]
        s ^= lsb
    words = []
    for w in range(16):
        uw = u[w] | (((p >> (3 * w)) & 7) << 8)
        c0 = _RU[uw]
        mask, val = pairs[w]
        mask &= 0xFFFF
        resid = (val ^ c0) & mask
        z = _ZMAP.get((mask << 16) | resid)
        if z is None:
            z = _solve_z(mask, resid)
        words.append(c0 ^ _KZ[z])
    return _struct.pack("<16H", *words)


def _read_exact(source, k):
    parts = []
    got = 0
    while got < k:
        chunk = source.read(k - got)
        if not chunk:
            break
        parts.append(chunk)
        got += len(chunk)
    return b"".join(parts)


def pack(source, n, writer):
    """从 source 收带像（WT01|u16行数|n*16B原样|u32 CRC32），校验通过后
    逐行编码并经 writer.write(i, 32B) 写带（每行恰一次）。
    坏魔数/错行数/截断/CRC错/尾随 -> 返 False 且零写；好件返 True。"""
    if not 1 <= n <= MAX_LINES:
        raise ValueError("n must be in 1..%d" % MAX_LINES)
    # 第一遍：流式校验（魔数、行数、CRC、尾随），不写任何东西。
    source.seek(0)
    hdr = _read_exact(source, 6)
    if len(hdr) < 6 or hdr[:4] != MAGIC:
        return False
    (count,) = _struct.unpack("<H", hdr[4:6])
    if count != n:
        return False
    crc = _zlib.crc32(hdr)
    remaining = 16 * n
    while remaining:
        chunk = source.read(remaining if remaining < 16384 else 16384)
        if not chunk:
            return False  # 截断
        crc = _zlib.crc32(chunk, crc)
        remaining -= len(chunk)
    tail = _read_exact(source, 4)
    if len(tail) < 4:
        return False  # 截断
    (stored,) = _struct.unpack("<I", tail)
    if stored != crc:
        return False  # CRC 错
    if source.read(1):
        return False  # 尾随
    # 第二遍：源稳定，重读逐行编码写带。
    source.seek(0)
    _read_exact(source, 6)
    for i in range(n):
        line = _read_exact(source, 16)
        if len(line) < 16:
            raise IOError("source changed between passes")
        pairs = list(writer.locks(i))
        if len(pairs) != 16:
            raise ValueError("locks(i) must give 16 (mask, value) pairs")
        writer.write(i, _encode_line(line, pairs))
    return True


def read_line(read, n, i):
    """仅凭一次 read(i) 取得的 32B，返回 (原样 bytes, i16 峰峰值)。
    读头无固位图；无错或任意单比特错读均读准。i 越界抛 ValueError 且零读。"""
    if not 1 <= n <= MAX_LINES:
        raise ValueError("n must be in 1..%d" % MAX_LINES)
    if not 0 <= i < n:
        raise ValueError("line index out of range")
    b = read(i)
    if len(b) != 32:
        raise ValueError("line read must return 32 bytes")
    u = [_GU[b[2 * w] | (b[2 * w + 1] << 8)] for w in range(16)]
    s = 0
    for w in range(16):
        uw = u[w]
        if uw:
            s ^= _EXP[_SLOTS[w] + _LOG[uw]]
    if s:
        hit = _ERRMAP.get(s)
        if hit is not None:  # 单错：纠正；其余情形超出承诺范围，按原样交付
            w, delta = hit
            u[w] ^= delta
    data = bytes(x & 0xFF for x in u)
    s8 = _struct.unpack("<8h", data)
    return data, max(s8) - min(s8)
