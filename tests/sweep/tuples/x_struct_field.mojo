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


struct P(Movable):
    var t: Tuple[T, Int]
    var k: Int

    def __init__(out self, a: Int):
        self.t = (T(a), a)
        self.k = 0

    def get(self) -> Tuple[T, Int]:
        return self.t

    def bump(mut self):
        self.t[1] += 1
        self.t[0] = T(self.t[1])


def main():
    var p = P(1)
    print(p.t[1], p.t[0].n)
    p.bump()
    print(p.t)
    var q = p.get()
    print(q)
    p.k = 3
    print(p.k)
