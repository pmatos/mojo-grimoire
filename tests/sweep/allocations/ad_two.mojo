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


def main():
    var t = T(1)
    var p = Pointer[T, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=t)))
    rp2(p, p)
    _ = t
