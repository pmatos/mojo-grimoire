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
    mix(mkh(3).t.next().next(), mkh(5).u, T(8).me().get())
    if mkh(11).n > 25:
        print("yes14")
    var h1 = H(mk(16).copy().next(), mkh(19).t.copy().next(), mkh(21).u.n)
    h1.copy().t.get()
    mix(mk(23), mk(h1.t.n), h1.n)
    ref r2 = h1.copy().u
    h1.u = r2
    print("end")


def f1():
    mk(3).next()
    print("p6", T(mkh(9).n).get())
    print("p11", H(mkh(13).t, T(15), 17).t.n, 20)
    va(mkh(23).u.copy())
    print("p25", (27 + 30), mkh(32).u.own(), mk(34).get())
    print("end")


def f2():
    _ = H(mkh(3).t, mk(5), 7).u
    ref r1 = H(mk(9).next(), mk(11).next(), 14).u
    _ = H(mk(17), T(19), 21).t
    print("p24", mkh(27).t.n, num(T(29).get()))
    print("p32", (r1.n + mkh(34).t.own()), mkh(36).u.make(mkh(38).n).eat())
    print("end")


def f3():
    ref r1 = mkh(mkh(2).t.make(5).n).u
    var h2 = H(r1, T(7), 10)
    if T(13).eat() > 12:
        print("yes16")
    rd(H(mk(18), mk(20), 23).t)
    rd(r1)
    print("p26", mk(29).get(), h2.t.make(31).n, (34 + num(37)))
    _ = mkh(40).t.make(r1.get())
    mkh(43).t.next().get()
    print("end")


def f4():
    var x1 = T(2).copy().copy()
    rd(H(x1, x1.next(), T(4).get()).t)
    var x2 = x1.make(x1.get())
    print("p7", (mkh(10).u.get() + num(mk(13).n)))
    va(x1^)
    rd(x2)
    H(x2, mkh(15).t, mk(18).n).u.next()
    var x3 = mkh(20).t
    print("end")


def f5():
    print("p3", T(5).get())
    print("p8", num(T(11).make(14).n), mkh((16 + 19)).n, 22)
    print("p24", 27)
    va(T(30).next())
    va(mkh(num(33)).u)
    print("p35", (mkh(38).n + mkh(40).u.n), mkh(43).t.n)
    _ = mkh(46).t
    print("p48", mkh(51).t.get(), T(54).get())
    print("end")


def f6():
    rd(H(T(2), mkh(5).t, 8).t)
    _ = mkh(T(11).n).u
    rd(mkh(14).u)
    ref r1 = mk(mkh(17).t.own()).me()
    print("p19", r1.make(21).make(mk(23).get()).n, mkh(26).u.next().n, 28)
    print("end")


def f7():
    if H(mkh(3).u.make(6), T(9).make(12), mk(14).n).n > 29:
        print("yes16")
    var h1 = H(T(18), mkh(21).t, 24)
    print("p27", (30 + 32))
    rd(h1.u.next())
    var h2 = mkh(mkh(35).t.n)
    mix(mk(37), T(40).next(), mkh(43).u.n)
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
