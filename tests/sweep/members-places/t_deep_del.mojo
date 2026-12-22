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


struct H(ImplicitlyCopyable):
    var t: T
    var u: T
    var n: Int

    def __init__(out self, var t: T, var u: T, n: Int):
        self.t = t^
        self.u = u^
        self.n = n

    def __deinit__(deinit self):
        print("hdel", self.n)


def mkh(n: Int) -> H:
    print("mkh", n)
    return H(T(n), T(n + 1), n)


@fieldwise_init
struct G(ImplicitlyCopyable):
    var h: H
    var k: Int

def mg(n: Int) -> G:
    return G(mkh(n), n)


def main():
    print("go")
    print(mg(1).h.t.next().n)
    print("after")
