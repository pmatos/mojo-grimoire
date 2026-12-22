@fieldwise_init
struct D(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, *, copy: Self):
        print("dcopy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("dmove", move.n)
        self.n = move.n + 10

    def __deinit__(deinit self):
        print("ddel", self.n)


struct C(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n

    @implicit
    def __init__(out self, d: D):
        print("convd", d.n)
        self.n = d.n

    def __init__(out self, a: Int, b: Int):
        print("two", a, b)
        self.n = a + b

    def __init__(out self, *, copy: Self):
        print("ccopy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("cmove", move.n)
        self.n = move.n + 10

    def __deinit__(deinit self):
        print("cdel", self.n)


struct O(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, var d: D):
        print("convo", d.n)
        self.n = d.n

    def __init__(out self, *, copy: Self):
        print("ocopy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("odel", self.n)


def e(n: Int) -> Int:
    print("e", n)
    return n


def md(n: Int) -> D:
    print("md", n)
    return D(n)


def f0(p0: O, p1: C):
    print("f0", p0.n, p1.n)


def f1(var p0: C, var p1: D):
    print("f1", p0.n, p1.n)


def f2(var p0: C, p1: O):
    print("f2", p0.n, p1.n)


def f3(p0: O, p1: C, p2: O, var p3: D):
    print("f3", p0.n, p1.n, p2.n, p3.n)


def f4(var p0: D, var p1: D, var p2: C):
    print("f4", p0.n, p1.n, p2.n)


def f5(var p0: C, p1: O, p2: C, p3: C):
    print("f5", p0.n, p1.n, p2.n, p3.n)


def f6(p0: C, p1: O, p2: O):
    print("f6", p0.n, p1.n, p2.n)


def f7(p0: C, p1: O, p2: C, p3: D):
    print("f7", p0.n, p1.n, p2.n, p3.n)


def f8(p0: Int, var p1: C, var p2: D, p3: C):
    print("f8", p0, p1.n, p2.n, p3.n)


def f9(var p0: C, p1: D):
    print("f9", p0.n, p1.n)


def t0():
    print("--", 0)
    var b = D(40)
    var a = D(41)
    f0(md(43), b)
    print("s")


def t1():
    print("--", 1)
    var b = D(30)
    var a = D(31)
    f1(md(33), a)
    print("s")


def t2():
    print("--", 2)
    var b = D(30)
    var a = D(31)
    f2(C(33), md(34))
    print("s", a.n, b.n)


def t3():
    print("--", 3)
    var b = D(50)
    var a = D(51)
    f3(a, b, a, md(56))
    print("s", a.n)


def t4():
    print("--", 4)
    var b = D(20)
    var a = D(21)
    f4(a, a, a)
    print("s", b.n)


def t5():
    print("--", 5)
    var a = D(30)
    f5(md(32), a, md(34), C(35))
    print("s")


def t6():
    print("--", 6)
    var b = D(20)
    var a = D(21)
    f6(md(23), a, a)
    print("s", b.n)


def t7():
    print("--", 7)
    var a = D(30)
    f7(a, md(33), 34, md(35))
    print("s")


def t8():
    print("--", 8)
    var b = D(50)
    var a = D(51)
    f8(53, 54, b, e(56))
    print("s", a.n, b.n)


def t9():
    print("--", 9)
    var b = D(20)
    var a = D(21)
    f9(b, md(24))
    print("s", a.n, b.n)


def main():
    t0()
    t1()
    t2()
    t3()
    t4()
    t5()
    t6()
    t7()
    t8()
    t9()
