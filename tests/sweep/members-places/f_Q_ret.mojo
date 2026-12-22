struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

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
struct H(ImplicitlyCopyable, RegisterPassable):
    var t: Q
    var u: Q
    var n: Int


def mk(n: Int) -> Q:
    print("mk", n)
    return Q(n)


def mkh(n: Int) -> H:
    print("mkh", n)
    return H(Q(n), Q(n + 1), n)


def rd(t: Q):
    print("rd", t.n)


def mu(mut t: Q):
    print("mu", t.n)


def va(var t: Q):
    print("va", t.n)


def rf(ref t: Q):
    print("rf", t.n)


@fieldwise_init
struct P(ImplicitlyCopyable, RegisterPassable):
    var t: Q


def ret() -> Q:
    return mkh(1).t


def main():
    print("go")
    var y = ret()
    print("y", y.n)
