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


def f(a: T, b: T):
    print("f", a.n, b.n)

def main():
    var ys: List[T] = [T(2)]
    var xs: List[T] = [T(1)]
    var a = xs[0:]
    var b = ys[0:]
    print("go")
    f(b[0], a[0])
    print("end")
