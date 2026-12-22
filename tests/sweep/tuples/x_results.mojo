struct T(ImplicitlyCopyable, Writable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def write_to(self, mut w: Some[Writer]):
        w.write("T", self.n)


def mk(a: Int) -> Tuple[T, T]:
    return T(a), T(a + 1)


def look(t: Tuple[T, T]) -> Int:
    return t[0].n + t[1].n


def main():
    var t = mk(1)
    print(look(t))
    print(look(mk(5)))
    t = mk(8)
    print(t)
