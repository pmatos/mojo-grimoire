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
    print("end")


def f1():
    print("f1")
    print("end")


def f2():
    print("f2")
    var x1 = T(1)
    var x2 = x1^
    x2 = T(2)
    var x3, x4 = (T(3), T(4))
    print("p5", x3.n, x4.n)
    var o5: Optional[T] = x4
    o5 = x3
    print("end")


def f3():
    print("f3")
    print("end")


def f4():
    print("f4")
    print("end")


def f5():
    print("f5")
    var x1 = T(1)
    print("p2", x1.n)
    x1 = T(3)
    print("end")


def f6():
    print("f6")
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
