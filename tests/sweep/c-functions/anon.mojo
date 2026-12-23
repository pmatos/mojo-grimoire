from std.ffi import c_int, external_call


def rd(a: Int) -> UInt8:
    return Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=a)[]


def wr(a: Int, v: UInt8):
    Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=a)[] = v


def adv(a: Int, n: Int, w: Int) -> c_int:
    return external_call["madvise", c_int](a, n, c_int(w))


def unm(a: Int, n: Int) -> c_int:
    return external_call["munmap", c_int](a, n)


def mp(n: Int, prot: Int = 3, fl: Int = 0x4022, fd: Int = -1, off: Int = 0) -> Int:
    return external_call["mmap", Int](Int(0), n, c_int(prot), c_int(fl), c_int(fd), off)


def main():
    var a = mp(10)
    print("page", a % 4096, a > 0, rd(a), rd(a + 9), rd(a + 4095))
    wr(a, 5)
    wr(a + 4095, 6)
    print("rw", rd(a), rd(a + 4095))
    print("seq", adv(a, 10, 2), rd(a))
    print("huge", adv(a, 4096, 14), rd(a))
    print("dontneed", adv(a, 4096, 4), rd(a), rd(a + 4095))
    print("unaligned", adv(a + 1, 10, 4), adv(a + 1, 10, 2), adv(a, 0, 2), adv(a, 0, 14), adv(a + 1, 0, 2))
    print("badadvice", adv(a, 10, 999), adv(a, -1, 2))
    print("unmap", unm(a, 10))
    print("again", unm(a, 10), adv(a, 10, 2), adv(a, 10, 4))
    print("unm bad", unm(a + 1, 10), unm(a, 0), unm(a, -5), unm(0, 4096))
    print("zero", mp(0), "neg", mp(-1), "noflags", mp(10, 3, 0x20), "badfd", mp(10, 1, 2, -1), mp(10, 1, 2, 77), "off", mp(10, 3, 0x22, -1, 1))
    var b = mp(1 << 40)
    print("big", b % 4096, b > 0, rd(b + (1 << 39)))
    wr(b + (1 << 39), 9)
    print(rd(b + (1 << 39)), unm(b, 1 << 40))
    var c = mp(12288)
    var d = mp(12288)
    print("disjoint", abs(c - d) >= 12288)
    wr(c, 1)
    wr(c + 4096, 2)
    wr(c + 8192, 3)
    print("partial", unm(c + 4096, 1), rd(c), rd(c + 8192))
    print("toobig", mp(1 << 48), mp(1 << 60))
