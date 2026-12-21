struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def f0():
    print("f0")
    var o1: Optional[T] = T(1)
    var o2 = o1
    print("p2", o2.value().n, o2.value().n, o1.value().n)
    print("p3", o1.value().n, o1.value().n, o2.value().n)
    var o3 = o2
    var x4, x5 = (T(4), o2.value())
    print("end")


def f1():
    print("f1")
    print("end")


def f2():
    print("f2")
    var x1, x2 = (T(1), T(2))
    print("end")


def f3():
    print("f3")
    print("end")


def f4():
    print("f4")
    var o1: Optional[T] = T(1)
    print("p2", o1.value().n, o1.value().n)
    print("end")


def f5():
    print("f5")
    var x1 = T(1)
    print("end")


def f6():
    print("f6")
    var x1, x2 = (T(1), T(2))
    x1, x2 = (T(3), x2)
    var x3, x4 = (x2, T(4))
    var t5 = (x2, x4)
    var x6 = x3
    print("p5", x6.n)
    x6, x4 = (T(6), T(7))
    print("end")


def f7():
    print("f7")
    var o1: Optional[T] = T(1)
    var o2: Optional[T] = o1.value()
    var t3 = (T(2), T(3))
    print("p4", t3[0].n)
    print("p5", o1.value().n)
    t3 = (t3[0], t3[1])
    o2.value() = o1.value()
    print("end")


def main():
    f0()
    f1()
    f2()
    f3()
    f4()
    f5()
    f6()
    f7()
