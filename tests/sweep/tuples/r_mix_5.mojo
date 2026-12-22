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
    print("p3", t1[0].n)
    var x2 = t1[1]
    var x3, x4 = (t1[1], t1[1])
    x4, x2 = (t1[0], x3)
    var x5, x6 = t1
    print("end")


def f1():
    print("f1")
    print("end")


def f2():
    print("f2")
    var o1: Optional[T] = T(1)
    o1 = o1.value()
    var o2: Optional[T] = o1.value()
    var o3: Optional[T] = o1.value()
    print("p2", o3.value().n, o2.value().n)
    var x4 = o1.take()
    print("end")


def f3():
    print("f3")
    var o1: Optional[T] = T(1)
    o1.value() = T(2)
    print("p3", o1.value().n, o1.value().n, o1.value().n)
    var x2, x3 = (o1.value(), o1.value())
    var x4 = o1.or_else(T(4))
    var x5 = o1.take()
    print("end")


def f4():
    print("f4")
    var o1: Optional[T] = T(1)
    var o2: Optional[T] = T(2)
    var o3: Optional[T] = T(3)
    var o4: Optional[T] = T(4)
    var x5, x6 = (T(5), o4.value())
    x6 = T(6)
    print("end")


def f5():
    print("f5")
    var t1 = (T(1), T(2))
    var t2 = (T(3), T(4))
    var t3 = t1
    var t4 = t2
    print("end")


def f6():
    print("f6")
    var o1: Optional[T] = T(1)
    var x2 = T(2)
    print("p3", x2.n, o1.value().n)
    var t3 = (T(4), x2)
    t3[1] = T(5)
    print("p6", o1.value().n)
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
