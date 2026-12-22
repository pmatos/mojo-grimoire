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


def f0(var p0: C, p1: D, p2: Int):
    print("f0", p0.n, p1.n, p2)


def f1(var p0: C, p1: C):
    print("f1", p0.n, p1.n)


def f2(p0: O, p1: D):
    print("f2", p0.n, p1.n)


def f3(p0: O, p1: C):
    print("f3", p0.n, p1.n)


def f4(p0: O, p1: O, var p2: C):
    print("f4", p0.n, p1.n, p2.n)


def f5(var p0: D, p1: C):
    print("f5", p0.n, p1.n)


def f6(p0: D, var p1: D, p2: D, p3: C):
    print("f6", p0.n, p1.n, p2.n, p3.n)


def f7(p0: C, var p1: C, p2: O):
    print("f7", p0.n, p1.n, p2.n)


def f8(p0: O, p1: Int, p2: D, p3: O):
    print("f8", p0.n, p1, p2.n, p3.n)


def f9(p0: O, var p1: D, var p2: D, p3: O):
    print("f9", p0.n, p1.n, p2.n, p3.n)


def t0():
    print("--", 0)
    var a = D(10)
    f0(a, md(13), 14)
    print("s", a.n)


def t1():
    print("--", 1)
    var b = D(10)
    var a = D(11)
    f1(C(13), 14)
    print("s", b.n)


def t2():
    print("--", 2)
    var a = D(50)
    f2(a, a)
    print("s")


def t3():
    print("--", 3)
    var a = D(50)
    f3(a, a)
    print("s")


def t4():
    print("--", 4)
    var a = D(20)
    f4(a, a, a)
    print("s")


def t5():
    print("--", 5)
    var a = D(40)
    f5(a, md(43))
    print("s")


def t6():
    print("--", 6)
    var a = D(30)
    f6(md(32), a, md(34), e(35))
    print("s")


def t7():
    print("--", 7)
    var a = D(20)
    f7(a, a, md(24))
    print("s")


def t8():
    print("--", 8)
    var b = D(20)
    var a = D(21)
    f8(md(23), 24, md(25), b)
    print("s", a.n, b.n)


def t9():
    print("--", 9)
    var a = D(50)
    f9(a, a, a, md(55))
    print("s", a.n)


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
