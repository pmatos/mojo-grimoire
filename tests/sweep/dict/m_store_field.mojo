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

    def bump(mut self):
        self.n += 10


struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def use(t: T):
    print("use", t.n)


def usem(t: M):
    print("use", t.n)


def chg(mut t: T):
    t.n += 10
    print("chg", t.n)


def chgm(mut t: M):
    t.n += 10
    print("chg", t.n)


def main() raises:
    var d = Dict[Int, M]()
    d[1] = M(1)
    d[1].n = 4
    usem(d[1])
    chgm(d[1])
