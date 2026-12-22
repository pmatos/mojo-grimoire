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
    print("p2", mkh(5).t.me().n)
    print("p8", mkh(11).n, 13, mkh(16).t.n)
    rd(T((18 + 21)).make(T(23).copy().own()))
    print("p25", H(mkh(27).u, T(29), 32).n)
    rd(mkh(35).u)
    var x1 = mkh(mkh(37).t.n).u
    print("end")


def f1():
    print("p2", num(4), mkh(7).t.eat(), num(10))
    mix(T(13).make(15), mk(17).make(20), (22 + 25))
    var x1 = mkh(27).t.make(num(29))
    _ = mkh(mkh(31).n).u
    va(x1)
    var x2 = mk(33).make(35).make(mkh(37).n)
    var h3 = mkh(mkh(39).u.n)
    mk(mkh(42).n).copy().next()
    print("end")


def f2():
    var x1 = mkh(3).u.make(num(mkh(6).u.get()))
    var x2 = mkh(9).t.make(x1.get())
    var h3 = H(mkh(11).t.make(mkh(14).n), mkh(17).u.make(19).next(), x2.n)
    ref r4 = mk(mkh(21).n).me()
    mix(T(24).make(27).make(mkh(29).u.n), x2.next(), mkh(32).n)
    mix(x2, h3.copy().u, h3.t.get())
    var x5 = T(34).make(37).next()
    rd(mk(40).make(42).make(mk(44).get()).next())
    print("end")


def f3():
    _ = H(mkh(2).t, mkh(4).t, num(6)).t
    var x1 = H(mkh(8).t, mk(10), 12).u
    va(x1^)
    var x2 = mkh(15).u
    var h3 = mkh(num(T(18).n))
    print("p20", 23, (mkh(26).u.get() + (28 + 30)), 32)
    h3.t = x2
    print("end")


def f4():
    var x1 = T(3).make(5).next()
    var x2 = x1
    var x3 = H(mk(8), mkh(10).t, 13).u
    va(mkh(15).t.next())
    rd(mk(18).next())
    print("p21", x1.n, mkh(23).n, ((26 + 29) + 31))
    print("p34", mkh(36).n, x2.get(), mkh(38).u.n)
    print("end")


def f5():
    var x1 = mk(2).next()
    _ = mkh(T(4).n).u
    mix(x1, T(6).next(), x1.get())
    rd(T(mkh(9).t.get()))
    mix(mk(11), mk(13).next(), mk(16).n)
    rd(x1)
    print("p19", x1.get())
    var x2 = x1
    print("end")


def f6():
    var h1 = H(mkh(3).u, mk(6), 8)
    var x2 = mkh(11).t
    h1.u = x2
    va(mkh(13).u)
    print("p15", mkh(17).u.get(), mk(19).own())
    h1.t = mkh(h1.n).u
    rd(mkh(22).t)
    var h3 = h1.copy()
    print("end")


def f7():
    var h1 = H(T(3), mk(6), 9)
    var x2 = h1.u.make(h1.t.get())
    var h3 = h1.copy()
    rd(mk(12).make(14))
    rd(h3.t.make(x2.n).make((h1.n + mk(17).n)))
    rd(x2.make(19).copy())
    var x4 = mkh(22).u.make(mk(24).n)
    ref r5 = H(H(mk(26), mk(29), 31).t, x4, num(T(33).n)).t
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
