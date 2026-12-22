struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        print("new", n)

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 100
        print("copy", copy.n)

    def __del__(deinit self):
        print("del", self.n)


def idx(i: Int) -> Int:
    print("idx", i)
    return i


def main():
    var xs: List[T] = [T(1), T(2)]
    for var x in xs:
        print("in")
    for var x in xs:
        print("in", x.n)
    print("s")
    var y = xs[idx(1)]
    print("t")
    var i = 1
    while i < 3:
        var z = xs[0]
        z = xs[idx(i - 1)]
        if i == 2:
            print("z", z.n)
        i += 1
    var ys = [xs[0], xs[1]]
    for var x in ys:
        x = T(5)
        print("x", x.n)
    print("e", xs[0].n)
