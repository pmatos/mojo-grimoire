struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n * 10

    def __deinit__(deinit self):
        print("del", self.n)


def f(a: T, b: T, c: T):
    print("call")


def main():
    var x = T(1)
    var y = T(2)
    var z = T(3)
    f(c=y, a=z, b=x)
    print("end")
