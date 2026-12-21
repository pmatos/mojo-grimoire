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
    if o1:
        print("full2")
    if o1:
        print("full3")
    var x2 = o1.or_else(T(4))
    o1 = None
    print("end")


def f1():
    print("f1")
    var t1 = (T(1), T(2))
    var t2 = t1
    print("p3", t2[0].n, t1[1].n, t1[0].n)
    var x3 = t2[0]
    print("end")


def f2():
    print("f2")
    var x1 = T(1)
    x1 = T(2)
    print("end")


def f3():
    print("f3")
    var o1: Optional[T] = T(1)
    print("p2", o1.value().n)
    print("p3", o1.value().n, o1.value().n, o1.value().n)
    print("end")


def f4():
    print("f4")
    var o1: Optional[T] = T(1)
    var o2 = o1
    print("end")


def f5():
    print("f5")
    var x1, x2 = (T(1), T(2))
    print("p3", x2.n)
    x1, x2 = (x1, T(4))
    print("end")


def f6():
    print("f6")
    print("end")


def f7():
    print("f7")
    var x1 = T(1)
    var o2: Optional[T] = x1
    var x3 = o2.take()
    var x4 = T(2)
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
