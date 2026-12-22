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


def main():
    var t = T(1)
    var p = Pointer[T, MutUntrackedOrigin](unsafe_from_address=Int(Pointer(to=t)))
    print("made")
    print(num(3))
    _ = t.n
    print("end")
