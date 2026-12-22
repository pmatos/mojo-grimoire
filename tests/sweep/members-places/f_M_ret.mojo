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


def mk(n: Int) -> M:
    print("mk", n)
    return M(n)


def mkh(n: Int) -> H:
    print("mkh", n)
    return H(M(n), M(n + 1), n)


def rd(t: M):
    print("rd", t.n)


def mu(mut t: M):
    print("mu", t.n)


def va(var t: M):
    print("va", t.n)


def rf(ref t: M):
    print("rf", t.n)


@fieldwise_init
struct P(Movable):
    var t: M


def ret() -> M:
    return mkh(1).t


def main():
    print("go")
    var y = ret()
    print("y", y.n)
