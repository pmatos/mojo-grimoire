struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def get(self) -> Int:
        print("get", self.n)
        return self.n

    def bump(mut self) -> Int:
        self.n += 10
        return self.n

    def own(var self) -> Int:
        print("own", self.n)
        return self.n

    def eat(deinit self) -> Int:
        print("eat", self.n)
        return self.n

    def me(ref self) -> ref [self] Self:
        print("me", self.n)
        return self

    def next(self) -> Self:
        print("next", self.n)
        return Self(self.n + 1)

    @staticmethod
    def make(n: Int) -> Self:
        print("make", n)
        return Self(n)


@fieldwise_init
struct H(Movable):
    var t: M
    var u: M
    var n: Int


struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("rdel", self.n)

    def __getitem__(self, i: Int) -> H:
        print("getitem", i)
        return H(M(self.n), M(self.n + 1), i)

    def __setitem__(mut self, i: Int, var v: H):
        print("setitem", i, v.t.n, v.u.n, v.n)
        self.n = v.n


def mk(n: Int) -> M:
    print("mk", n)
    return M(n)


def main():
    var r = R(5)
    print("go")
    print(r[1].t.n)
    print("after")
