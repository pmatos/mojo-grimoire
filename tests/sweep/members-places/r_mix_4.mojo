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
    va(mkh(3).u)
    print("p5", num(T(7).get()), mkh(10).t.get(), mkh(13).t.next().n)
    if mkh(16).u.n > 12:
        print("yes18")
    rd(H(mkh(20).t.make(23), mkh(26).u.next(), mkh(28).n).t)
    print("p31", (34 + 37), mkh(39).t.eat())
    var h1 = mkh(41)
    h1.t = mk(44)
    print("end")


def f1():
    ref r1 = mkh(mkh(3).t.n).t
    mkh(6).u.next()
    var h2 = mkh(9)
    print("p12", mkh(14).u.n, mkh(17).u.make(mkh(20).n).n, h2.u.make(num(22)).n)
    ref r3 = mk((T(25).next().n + h2.u.make(28).eat())).me()
    print("p31", num((num(34) + h2.u.n)))
    var x4 = mkh(36).t
    var h5 = mkh(r1.n)
    print("end")


def f2():
    print("p2", (num(mkh(5).u.get()) + T(8).n), 10, mkh(13).t.n)
    mix(H(mkh(16).t, mkh(18).t.make(20), 22).t, mkh(25).u.next(), mkh(28).t.eat())
    var h1 = H(mk(31).make(33).next(), mkh(35).u.copy(), mkh(37).t.n)
    if mkh(39).t.make(42).get() > 26:
        print("yes44")
    rd(mkh(47).u)
    print("end")


def f3():
    print("p2", 5)
    var x1 = H(mkh(8).t, T(10), 13).u
    print("p15", num(17))
    ref r2 = mkh(19).u
    print("p22", mkh(25).u.get(), mkh(27).t.make(30).own())
    mix(T(33).copy().next().copy(), mkh(35).u.make(37).me(), x1.make(39).copy().get())
    rd(r2)
    print("end")


def f4():
    var x1 = H(mkh(2).t, mkh(4).u, 7).u
    print("p9", (mkh(12).t.n + mkh(15).n), H(mkh(17).u.next(), x1, T(19).get()).n, mkh(22).t.make(25).n)
    print("p27", x1.get())
    if mk(29).copy().get() > 3:
        print("yes31")
    rd(H(mkh(33).u, mkh(35).u, 38).u)
    _ = mkh(40).t
    T(43).copy().get()
    print("end")


def f5():
    var h1 = H(mkh(2).t, T(5), 7)
    ref r2 = mkh(mkh(10).t.n).u
    if mkh(13).n > 30:
        print("yes15")
    var x3 = r2
    h1.t = mk(18).me().make(mkh(20).u.get())
    var h4 = h1.copy()
    mix(H(r2, r2, 23).t, mkh(26).u, mk(28).next().get())
    var x5 = T(30).next()
    print("end")


def f6():
    var x1 = H(mkh(2).t, mk(4), 7).u.next()
    rd(H(T(10), T(13), 15).t)
    var x2 = mkh(17).t.make(20).make(mkh(23).t.get()).copy()
    x2 = mkh(26).t
    var h3 = H(mk(29).make(32).next(), mkh(34).u.next(), T(37).next().n)
    print("p40", T(43).n)
    if (46 + 48) > 6:
        print("yes50")
    x2 = H(mk(53).next(), x2, 56).t
    print("end")


def f7():
    var x1 = mkh(2).t.make(mk(4).n).next()
    T(6).get()
    var x2 = mkh(8).u.make(mkh(10).n)
    mix(mkh(12).u, x2, mkh(15).n)
    if mkh(18).n > 24:
        print("yes21")
    var h3 = H(mkh(24).u, mkh(26).t, mkh(28).t.n)
    mix(mkh(31).t.next().me(), x1.make(34).make(((37 + 40) + 42)), x2.make(h3.t.get()).n)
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
