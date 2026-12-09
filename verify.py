#!/usr/bin/env python3
"""verify.py — witness 库验收。

覆盖：坏魔数/错行数/截断/CRC错/尾随的拒收（返 False 且零写）、
拒坏后原写头续收好件、满带（n=16384，Random(9173) 造原样、
Random(9174) 逐行每字三固位加随机固值、每行翻一位）纠错读回、
峰峰值边界（-32768 与 32767 同行得 65535）、read_line 越界零读、
以及“备料及导入后，验封至逐行冷查” tracemalloc 峰值增量 <= 128KiB。
任一检查失败以非零退出码报告。
"""

import random
import struct
import sys
import tracemalloc
import zlib

import witness

N = 16384
BUDGET = 128 * 1024


def fail(msg):
    print("VERIFY FAIL: " + msg, file=sys.stderr)
    raise SystemExit(1)


def check(cond, msg):
    if not cond:
        fail(msg)


class Source:
    """可 seek(0)、read(k) 短读（每次至多 step 字节）、空读为末尾的源。"""

    def __init__(self, data, step=7):
        self._data = data
        self._pos = 0
        self._step = step

    def seek(self, pos):
        self._pos = pos

    def read(self, k):
        if self._pos >= len(self._data):
            return b""
        k = min(k, self._step, len(self._data) - self._pos)
        out = self._data[self._pos:self._pos + k]
        self._pos += k
        return out


class Writer:
    """写头：校验固位取固值、计每行写入次数、存 32B 行。"""

    def __init__(self, n, locks):
        self.n = n
        self._locks = locks
        self.tape = bytearray(32 * n)
        self.writes = [0] * n

    def locks(self, i):
        return self._locks[i]

    def write(self, i, b):
        check(len(b) == 32, "write block must be 32 bytes")
        for w in range(16):
            mask, val = self._locks[i][w]
            word = b[2 * w] | (b[2 * w + 1] << 8)
            if (word & mask) != (val & mask):
                fail("fixed bits not honoured on line %d word %d" % (i, w))
        self.writes[i] += 1
        self.tape[32 * i:32 * i + 32] = b


def image(data, count=None, magic=b"WT01", crc_ok=True, trailing=b""):
    if count is None:
        count = len(data) // 16
    head = magic + struct.pack("<H", count) + data
    crc = zlib.crc32(head)
    if not crc_ok:
        crc ^= 1
    return head + struct.pack("<I", crc) + trailing


def main():
    # ---------------- 备料（计入测量窗口之前） ----------------
    data = random.Random(9173).randbytes(16 * N)
    rng = random.Random(9174)
    locks = []
    flips = []
    for _i in range(N):
        line_locks = []
        for _w in range(16):
            pos = rng.sample(range(16), 3)      # 每字抽三固定位
            bits = rng.getrandbits(3)           # 随机固值
            mask = (1 << pos[0]) | (1 << pos[1]) | (1 << pos[2])
            val = 0
            for j, p in enumerate(pos):
                if (bits >> j) & 1:
                    val |= 1 << p
            line_locks.append((mask, val))
        locks.append(line_locks)
        flips.append(rng.randrange(256))        # 每行翻一位
    good = image(data, count=N)

    # ---------------- 拒坏：五类坏件均返 False 且零写 ----------------
    bad_cases = [
        ("bad magic", image(data, count=N, magic=b"WT02")),
        ("wrong line count", image(data, count=N - 1)),
        ("truncated", good[:-9]),
        ("crc mismatch", image(data, count=N, crc_ok=False)),
        ("trailing bytes", good + b"\x00"),
    ]
    for name, blob in bad_cases:
        w = Writer(N, locks)
        res = witness.pack(Source(blob), N, w)
        check(res is False, "pack must reject %s" % name)
        check(sum(w.writes) == 0, "pack must write nothing on %s" % name)
    print("reject-bad: 5 bad kinds rejected with zero writes")

    # ---------------- 续收：拒坏后原写头续收好件 ----------------
    w = Writer(N, locks)
    check(witness.pack(Source(bad_cases[3][1]), N, w) is False, "reject before reuse")
    src = Source(good)
    src.read(11)  # 源初始不在零位也应正常（pack 先 seek(0)）
    check(witness.pack(src, N, w) is True, "writer must accept good pack after reject")
    check(all(c == 1 for c in w.writes), "each line written exactly once")
    print("reuse-after-reject: same writer accepted good pack")

    # ---------------- 参数校验 ----------------
    try:
        witness.pack(Source(good), 0, Writer(N, locks))
        fail("pack must raise ValueError for n=0")
    except ValueError:
        pass
    calls = []

    def spy_read(i):
        calls.append(i)
        return bytes(32)

    for bad_i in (-1, N):
        try:
            witness.read_line(spy_read, N, bad_i)
            fail("read_line must raise ValueError for i=%d" % bad_i)
        except ValueError:
            pass
    check(not calls, "read_line must perform zero reads on out-of-range index")
    print("argument checks: ValueError raised, zero reads on out-of-range")

    # ---------------- 单行：峰峰值边界 + 全部 256 个翻转位 ----------------
    edge = struct.pack("<8h", -32768, 32767, 0, 1, -1, 100, -100, 32766)
    ew = Writer(1, [[(0b111, 0b010)] * 16])
    check(witness.pack(Source(image(edge, count=1)), 1, ew) is True, "small pack")
    line0 = bytes(ew.tape[:32])
    for flip in range(-1, 256):  # -1 = 无错
        def read1(i, flip=flip):
            b = bytearray(line0)
            if flip >= 0:
                b[flip >> 3] ^= 1 << (flip & 7)
            return bytes(b)

        orig, p2p = witness.read_line(read1, 1, 0)
        check(orig == edge, "single-line round trip with flip %d" % flip)
        check(p2p == 65535, "peak-to-peak of -32768..32767 must be 65535")
    print("single-line: 256/256 flipped bits corrected, p2p edge = 65535")

    # ---------------- 测量窗口：验封（pack）至逐行冷查 ----------------
    writer = Writer(N, locks)
    source = Source(good)
    tracemalloc.start()
    base_current, _ = tracemalloc.get_traced_memory()
    tracemalloc.reset_peak()

    check(witness.pack(source, N, writer) is True, "full-tape pack")
    check(all(c == 1 for c in writer.writes), "full tape: each line written exactly once")

    def read(i):
        b = bytearray(writer.tape[32 * i:32 * i + 32])
        f = flips[i]
        b[f >> 3] ^= 1 << (f & 7)  # 每行翻一位
        return bytes(b)

    for i in range(N):
        orig, p2p = witness.read_line(read, N, i)
        want = data[16 * i:16 * i + 16]
        if orig != want:
            fail("cold read mismatch on line %d" % i)
        s = struct.unpack("<8h", want)
        if p2p != max(s) - min(s):
            fail("peak-to-peak mismatch on line %d" % i)

    _cur, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    delta = peak - base_current
    check(delta <= BUDGET, "tracemalloc peak delta %d > %d" % (delta, BUDGET))
    print("full tape: %d lines error-corrected readback OK" % N)
    print("memory: tracemalloc peak delta %.1f KiB <= 128 KiB" % (delta / 1024.0))
    print("VERIFY OK")


if __name__ == "__main__":
    main()
