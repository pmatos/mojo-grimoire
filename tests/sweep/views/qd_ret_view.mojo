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


def f(ref xs: List[T]) -> Span[T, origin_of(xs[0])]:
    return xs[1:]

def main():
    var xs: List[T] = [T(1), T(2)]
    var a = f(xs)
    print("go")
    a[0].n = 7
    print(a[0].n)
    print("end")
