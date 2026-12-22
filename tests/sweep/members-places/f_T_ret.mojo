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

    def __add__(self, o: Self) -> Self:
        print("add", self.n, o.n)
        return Self(self.n + o.n)

    def __neg__(self) -> Self:
        print("neg", self.n)
        return Self(-self.n)


@fieldwise_init
struct H(ImplicitlyCopyable):
    var t: T
    var u: T
    var n: Int


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def mkh(n: Int) -> H:
    print("mkh", n)
    return H(T(n), T(n + 1), n)


def idt(ref t: T) -> ref [t] T:
    return t


def idh(ref h: H) -> ref [h] H:
    return h


def rd(t: T):
    print("rd", t.n)


def va(var t: T):
    print("va", t.n)


def mu(mut t: T):
    print("mu", t.n)


def rf(ref t: T):
    print("rf", t.n)


def num(n: Int) -> Int:
    print("num", n)
    return n


def two(a: Int, b: Int):
    print("two", a, b)


@fieldwise_init
struct P(ImplicitlyCopyable):
    var t: T


def ret() -> T:
    return mkh(1).t


def main():
    print("go")
    var y = ret()
    print("y", y.n)
