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
    var x1, x2 = (T(1), T(2))
    var o3: Optional[T] = x2
    print("end")


def f1():
    print("f1")
    print("end")


def f2():
    print("f2")
    var x1, x2 = (T(1), T(2))
    var t3 = (x1, x1)
    var x4, x5 = t3
    x5, x4 = (T(3), x2)
    print("end")


def f3():
    print("f3")
    var o1: Optional[T] = T(1)
    var o2: Optional[T] = o1.value()
    print("p2", o1.value().n, o1.value().n)
    var t3 = (o2.value(), o2.value())
    print("p3", t3[1].n)
    o2 = None
    var o4: Optional[T] = t3[1]
    t3 = (T(4), t3[1])
    var x5 = T(5)
    print("end")


def f4():
    print("f4")
    var x1, x2 = (T(1), T(2))
    print("p3", x1.n)
    var t3 = (x2, T(4))
    x2 = t3[0]
    print("p5", t3[1].n, t3[0].n, t3[1].n)
    x2 = T(6)
    t3[1] = T(7)
    print("end")


def f5():
    print("f5")
    print("end")


def f6():
    print("f6")
    var x1, x2 = (T(1), T(2))
    var o3: Optional[T] = x2
    print("p3", x2.n)
    print("end")


def f7():
    print("f7")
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
