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
    var t1 = (T(1), T(2))
    var t2 = (T(3), T(4))
    print("p5", t1[0].n)
    print("end")


def f1():
    print("f1")
    var t1 = (T(1), T(2))
    var t2 = t1
    var x3, x4 = t1
    var o5: Optional[T] = t1[1]
    x4, x3 = (T(3), x3)
    o5 = None
    print("p4", x3.n, x3.n, t2[1].n)
    var o6: Optional[T] = t2[1]
    print("end")


def f2():
    print("f2")
    var o1: Optional[T] = T(1)
    print("p2", o1.value().n, o1.value().n)
    var x2 = T(3)
    var x3 = o1.value()
    print("p4", o1.value().n, x2.n, x3.n)
    print("end")


def f3():
    print("f3")
    var o1: Optional[T] = T(1)
    var t2 = (o1.value(), o1.value())
    o1.value() = t2[0]
    t2 = (T(2), o1.value())
    var t3 = t2
    print("end")


def f4():
    print("f4")
    var o1: Optional[T] = T(1)
    var x2 = o1.or_else(T(2))
    o1.value() = x2
    print("end")


def f5():
    print("f5")
    var t1 = (T(1), T(2))
    print("end")


def f6():
    print("f6")
    var o1: Optional[T] = T(1)
    var x2 = o1.value()
    var x3, x4 = (T(2), T(3))
    var x5 = o1.or_else(T(4))
    var o6: Optional[T] = x2
    print("end")


def f7():
    print("f7")
    var o1: Optional[T] = T(1)
    o1 = T(2)
    if o1:
        print("full3")
    print("p4", o1.value().n, o1.value().n, o1.value().n)
    if o1:
        print("full5")
    var x2 = T(6)
    x2 = T(7)
    print("p8", x2.n, o1.value().n, x2.n)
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
