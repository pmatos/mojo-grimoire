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
    var x2 = o1.value()
    var t3 = (x2, o1.value())
    var x4 = o1.or_else(T(2))
    o1 = None
    print("end")


def f1():
    print("f1")
    var t1 = (T(1), T(2))
    var o2: Optional[T] = t1[1]
    t1 = (t1[0], o2.value())
    var x3 = o2.or_else(T(3))
    var o4: Optional[T] = o2.value()
    var o5: Optional[T] = o4.value()
    print("end")


def f2():
    print("f2")
    print("end")


def f3():
    print("f3")
    var t1 = (T(1), T(2))
    var x2, x3 = t1
    x3, x2 = (T(3), t1[0])
    print("end")


def f4():
    print("f4")
    var x1, x2 = (T(1), T(2))
    x2, x1 = (T(3), T(4))
    var o3: Optional[T] = x2^
    print("end")


def f5():
    print("f5")
    var x1, x2 = (T(1), T(2))
    x2, x1 = (T(4), T(5))
    var x3, x4 = (x1, x2^)
    x4, x1 = (x3, T(6))
    print("p7", x3.n, x4.n)
    print("p8", x3.n, x1.n)
    print("end")


def f6():
    print("f6")
    var o1: Optional[T] = T(1)
    print("end")


def f7():
    print("f7")
    var o1: Optional[T] = T(1)
    var x2 = o1.take()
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
