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


def f[S: ImplicitlyCopyable](s: S) -> S:
    return s

def main():
    var xs: List[T] = [T(1), T(2)]
    print("go")
    var a = f(xs[1:])
    print("mid")
    print(a[0].n)
    print("end")
