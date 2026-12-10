struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def __add__(self, o: T) -> T:
        print("add", self.n, o.n)
        return T(self.n + o.n)

    def plus(self, o: T) -> T:
        print("plus", self.n, o.n)
        return T(self.n + o.n + 100)


struct H(Movable):
    var u: T
    var v: T

    def __init__(out self, var u: T, var v: T):
        self.u = u^
        self.v = v^


struct G(Movable):
    var u: T
    var v: T

    def __init__(out self, var u: T, var v: T):
        self.u = u^
        self.v = v^

    def __deinit__(deinit self):
        print("del G", self.u.n, self.v.n)


struct HH(Movable):
    var h: H
    var w: T

    def __init__(out self, var h: H, var w: T):
        self.h = h^
        self.w = w^


def first(a: T, b: T) -> T:
    print("first", a.n, b.n)
    return a


def first3(a: T, b: T, c: T) -> T:
    print("first3", a.n, b.n, c.n)
    return a


def mk(k: Int) -> T:
    print("mk", k)
    return T(k)


def viewt(ref a: T) -> ref [a] T:
    print("viewt", a.n)
    return a


def flag(k: Int) -> Bool:
    print("flag", k)
    return k > 0


struct S(Movable):
    var u: T
    var v: T

    def __init__(out self, var u: T, var v: T):
        self.u = u^
        self.v = v^

    def go(mut self):
        var b = T(5)
        self.u = first3(self.u, mk(7), b)
        print("go done")


def main():
    var s = S(T(1), T(2))
    s.go()
    print("s", s.u.n)
