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


struct R(Movable):
    var t: T

    def __init__(out self, n: Int):
        self.t = T(n)

    def __deinit__(deinit self):
        print("rdel", self.t.n)

    def __getitem__(ref self, i: Int) -> ref [self.t] T:
        print("getitem", i)
        return self.t

    def __setitem__(mut self, i: Int, v: T):
        print("setitem", i, v.n)
        self.t = v


def mr(n: Int) -> R:
    print("mr", n)
    return R(n)


def inc(mut n: Int):
    n += 1


def main():
    var r = mr(5)
    print("go")
    inc(r[1].n)
    print("mid")
    print(r[1].n)
    print("after")
