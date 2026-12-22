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
    var o2: Optional[T] = T(2)
    var o3: Optional[T] = T(3)
    print("p4", x1.n, o3.value().n, o2.value().n)
    var x4, x5 = (T(5), o3.value())
    print("end")


def f1():
    print("f1")
    var t1 = (T(1), T(2))
    var x2, x3 = t1
    var t4 = t1
    print("p3", x2.n, x2.n, t4[1].n)
    print("end")


def f2():
    print("f2")
    print("end")


def f3():
    print("f3")
    var t1 = (T(1), T(2))
    t1[0] = T(3)
    print("end")


def f4():
    print("f4")
    var x1, x2 = (T(1), T(2))
    x1, x2 = (x2, x2)
    print("p3", x1.n)
    x1 = T(4)
    x1 = x2
    x2, x1 = (T(5), x2)
    print("end")


def f5():
    print("f5")
    var o1: Optional[T] = T(1)
    o1 = o1.value()
    print("end")


def f6():
    print("f6")
    var o1: Optional[T] = T(1)
    var x2 = o1.take()
    o1 = x2
    print("end")


def f7():
    print("f7")
    var x1, x2 = (T(1), T(2))
    var o3: Optional[T] = T(3)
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
