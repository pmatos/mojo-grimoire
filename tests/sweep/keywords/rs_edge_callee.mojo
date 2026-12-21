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


def e(n: Int) -> Int:
    print("e", n)
    return n


def f(a: T, var b: T, c: Int) raises:
    print("call", a.n, b.n, c)
    raise Error("y")


def main():
    try:
        var o = T(9)
        var x = T(1)
        f(c=e(3), b=T(2), a=x)
        print(o.n)
    except:
        print("h")
