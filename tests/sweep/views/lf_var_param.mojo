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


def f(var xs: List[T]):
    var a = xs[1:]
    print("mid")
    print(a[0].n)
    print("fend")

def main():
    f([T(1), T(2)])
