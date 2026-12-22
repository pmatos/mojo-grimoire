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


def main() raises:
    var xs: List[T] = [T(1), T(2)]
    xs[0:].swap_elements(0, 1)
    print(xs[0].n)
