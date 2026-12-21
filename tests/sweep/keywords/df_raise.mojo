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


def f(a: Int, b: T = T(8)) raises:
    print("call", a, b.n)
    raise Error("y")


def main():
    try:
        f(a=1)
    except:
        print("h")
    print("end")
