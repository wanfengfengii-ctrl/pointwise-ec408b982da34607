#!/usr/bin/env python3
"""demo.py — witness 库演示：异常输入受控拒绝，合法输入纠错解码。"""

import random
import struct
import zlib

import witness


class Source:
    """短读源：read(k) 每次至多返回 step 字节。"""

    def __init__(self, data, step=5):
        self._d, self._p, self._s = data, 0, step

    def seek(self, pos):
        self._p = pos

    def read(self, k):
        if self._p >= len(self._d):
            return b""
        k = min(k, self._s, len(self._d) - self._p)
        out = self._d[self._p:self._p + k]
        self._p += k
        return out


class Writer:
    def __init__(self, n, locks):
        self._locks = locks
        self.tape = bytearray(32 * n)
        self.writes = [0] * n

    def locks(self, i):
        return self._locks[i]

    def write(self, i, b):
        assert len(b) == 32
        self.writes[i] += 1
        self.tape[32 * i:32 * i + 32] = b


def main():
    n = 4
    rng = random.Random(2024)
    # 原样：4 行 × 8 个 i16（含 -32768 与 32767 展示峰峰值）
    samples = [
        [-32768, 32767, 0, 100, -100, 12345, -12345, 1],
        [300, -301, 0, 0, 0, 0, 0, 0],
        [1, 2, 3, 4, 5, 6, 7, 8],
        [-8000, 9000, -10000, 11000, -12000, 13000, -14000, 15000],
    ]
    data = b"".join(struct.pack("<8h", *row) for row in samples)
    # 每行每字抽三固定位和随机固值（磨损写头）
    locks = []
    for _ in range(n):
        ll = []
        for _ in range(16):
            pos = rng.sample(range(16), 3)
            mask = sum(1 << p for p in pos)
            val = sum(rng.getrandbits(1) << p for p in pos)
            ll.append((mask, val))
        locks.append(ll)

    img = b"WT01" + struct.pack("<H", n) + data
    img += struct.pack("<I", zlib.crc32(img))

    # 1) 异常输入：CRC 被篡改 -> 受控拒绝（False 且零写）
    bad = bytearray(img)
    bad[10] ^= 0xFF
    w = Writer(n, locks)
    res = witness.pack(Source(bytes(bad)), n, w)
    print("tampered image: pack -> %s, writes = %d (rejected)"
          % (res, sum(w.writes)))

    # 2) 合法输入：同一写头续收好件
    w = Writer(n, locks)
    res = witness.pack(Source(img), n, w)
    print("good image:     pack -> %s, writes per line = %s"
          % (res, w.writes))

    # 3) 读回：第 1 行额外翻一个错读位，逐行纠错读回原样与峰峰值
    def read(i):
        b = bytearray(w.tape[32 * i:32 * i + 32])
        if i == 1:
            b[9] ^= 0x40  # 额外错读一位
        return bytes(b)

    for i in range(n):
        orig, p2p = witness.read_line(read, n, i)
        got = struct.unpack("<8h", orig)
        ok = orig == data[16 * i:16 * i + 16]
        print("line %d: ok=%s p2p=%5d samples=%s%s"
              % (i, ok, p2p, got, "  (1 flipped bit corrected)" if i == 1 else ""))


if __name__ == "__main__":
    main()
