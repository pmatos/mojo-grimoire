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
    var x1 = T(1)
    print("end")


def f1():
    print("f1")
    var t1 = (T(1), T(2))
    var x2 = t1[1]
    var x3, x4 = (T(3), t1[1])
    print("p4", x2.n)
    var x5, x6 = (x4, x2)
    print("end")


def f2():
    print("f2")
    var x1, x2 = (T(1), T(2))
    print("end")


def f3():
    print("f3")
    var t1 = (T(1), T(2))
    print("p3", t1[0].n)
    var o2: Optional[T] = t1[0]
    o2.value() = t1[1]
    print("end")


def f4():
    print("f4")
    var x1 = T(1)
    var o2: Optional[T] = x1
    var o3: Optional[T] = T(2)
    print("end")


def f5():
    print("f5")
    var x1, x2 = (T(1), T(2))
    x1, x2 = (x2, x2)
    print("end")


def f6():
    print("f6")
    var o1: Optional[T] = T(1)
    var o2: Optional[T] = T(2)
    print("p3", o2.value().n, o2.value().n)
    var t3 = (T(4), o2.value())
    o2 = t3[1]
    o1.value() = t3[1]
    print("p5", t3[1].n)
    t3 = (t3[1], o2.value())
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
