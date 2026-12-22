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


def num(n: Int) -> Int:
    print("num", n)
    return n


def rd(t: T):
    print("rd", t.n)


def va(var t: T):
    print("va", t.n)


def mix(var a: T, b: T, c: Int):
    print("mix", a.n, b.n, c)


def f0():
    mk(num((3 + 6))).next()
    var x1 = mkh(8).u.make(10).next()
    print("p12", mkh(num(15)).n, num(mkh(17).n))
    mix(T(19).make(22).next(), mkh(25).u, T(27).get())
    x1 = mk(29).next().make(mkh(32).n)
    print("end")


def f1():
    va(T(3).next().make(num(6)).next())
    var x1 = T(mkh(9).t.eat())
    mk(11).make(13).next()
    var x2 = T(16).make(18).make(mkh(21).n)
    if T(23).make(25).next().get() > 28:
        print("yes27")
    if mk(30).me().own() > 19:
        print("yes32")
    _ = mk(35).next()
    print("end")


def f2():
    if num(3) > 16:
        print("yes6")
    print("p8", mkh(11).u.get(), mk(13).get(), H(T(16), mkh(19).t, 22).n)
    ref r1 = mkh(num(25)).t
    _ = mkh(27).u.next()
    ref r2 = mk(mk(29).get()).me()
    _ = mkh(31).t
    var x3 = T(33).make(35).next()
    print("end")


def f3():
    print("p3", T(6).next().get(), num(H(T(8), T(10), 12).n))
    ref r1 = mkh(14).u
    rd(mkh(17).u.next().next())
    var x2 = mkh(20).t.copy()
    var h3 = H(mkh(23).t, r1, r1.next().n)
    rd(x2)
    var h4 = mkh(r1.own())
    print("end")


def f4():
    if 2 > 18:
        print("yes4")
    print("p7", mkh(10).t.next().get(), mkh(12).n, mkh(14).t.next().eat())
    var x1 = T(16).make(18)
    rd(mkh(20).u.make(23))
    var h2 = mkh(mkh(25).n)
    print("p28", mkh(30).n, mk(33).eat())
    _ = mk(mkh(36).t.n).make(mk(38).n)
    x1 = T(41).copy()
    print("end")


def f5():
    var h1 = mkh(3)
    _ = T(5).make(7)
    print("p10", 13)
    mix(mkh(15).t, mkh(17).u, mk(19).n)
    print("p22", num(h1.copy().t.n), num(25), h1.t.n)
    mix(mkh(27).u, mkh(29).u, (h1.t.get() + mkh(31).u.n))
    h1.t = T(T(33).get()).make(T(36).get())
    mkh(38).u.get()
    print("end")


def f6():
    print("p3", mk(mkh(5).u.n).get(), 7, mkh(9).u.eat())
    if 12 > 7:
        print("yes14")
    print("p17", mk(20).make(22).n)
    var x1 = mkh(24).t.make(27).make(T(29).n)
    print("p32", mkh(35).t.next().get(), mk(mk(38).get()).n)
    rd(x1^)
    print("end")


def f7():
    print("p2", num(4), 6)
    var h1 = H(mkh(9).u, mkh(11).u, 13)
    mix(H(mkh(16).t, mkh(19).u, 21).u, h1.u, (mkh(24).n + num(26)))
    print("p28", h1.u.n, mkh(30).u.make(33).n)
    var h2 = mkh((35 + 38))
    rd(h2.u)
    print("p40", mkh(42).u.get())
    va(h2.u.make(mk(44).me().n))
    print("end")


def main():
    print("f0")
    f0()
    print("f1")
    f1()
    print("f2")
    f2()
    print("f3")
    f3()
    print("f4")
    f4()
    print("f5")
    f5()
    print("f6")
    f6()
    print("f7")
    f7()
