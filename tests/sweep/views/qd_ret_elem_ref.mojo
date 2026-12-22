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


def f(ref xs: List[T]) -> ref [xs[0]] T:
    return xs[1:][0]

def main():
    var xs: List[T] = [T(1), T(2)]
    print("go")
    ref r = f(xs)
    print("mid")
    r.n = 8
    print(r.n)
    print("end")
