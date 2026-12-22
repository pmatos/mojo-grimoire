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


def rp2(p: Pointer[T, _], q: Pointer[T, _]):
    print("rp2", p[].n, q[].n)


def f(ref b: T) -> ImmPointer[T, origin_of(b)]:
    return Pointer(to=b)


def main():
    var t = T(1)
    rp2(f(t), f(t))
