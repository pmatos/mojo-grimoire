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


def num(n: Int) -> Int:
    print("num", n)
    return n


def rp2(p: Pointer[T, _], q: Pointer[T, _]):
    print("rp2", p[].n, q[].n)


def main():
    var a = T(1)
    var b = T(2)
    var p = Pointer(to=a) if num(1) == 1 else Pointer(to=b)
    rp2(p, Pointer(to=b))
