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


def f(mut n: T, k: T):
    n.n += k.n

def main():
    var xs: List[T] = [T(1), T(2)]
    var a = xs[0:]
    f(a[0], a[1])
