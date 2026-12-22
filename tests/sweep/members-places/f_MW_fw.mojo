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


struct H(Movable):
    var t: M
    var u: M
    var n: Int

    def __init__(out self, var t: M, var u: M, n: Int):
        self.t = t^
        self.u = u^
        self.n = n

    def __deinit__(deinit self):
        print("hdel", self.n)


def mkh(n: Int) -> H:
    print("mkh", n)
    return H(M(n), M(n + 1), n)


@fieldwise_init
struct P(Movable):
    var t: M


def main():
    print("go")
    var p = P(mkh(1).t)
    print("p", p.t.n)
    print("after")
