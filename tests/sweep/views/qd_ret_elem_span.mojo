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


def f(s: Span[T, _]) -> ref [s.origin] T:
    return s[0]

def main():
    var xs: List[T] = [T(1), T(2)]
    print("go")
    ref r = f(xs[1:])
    print("mid")
    r.n = 8
    print(r.n)
    print("end")
