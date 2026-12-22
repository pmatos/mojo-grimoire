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


def f(xs: List[T]) -> Int:
    var a = xs[0:]
    return a[0].n

def main():
    var xs: List[T] = [T(1), T(2)]
    print(f(xs))
    print("end")
