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
    var x1 = mkh(3).t.make(mkh(6).t.get())
    _ = mkh(9).u.make(12).make(num(15))
    mix(H(T(17), mk(19), 22).t.make(num(mkh(24).u.get())), H(mkh(26).t, mk(28), 30).t.make(num(mkh(33).u.get())), x1.next().n)
    rd(mk(H(mkh(35).u, T(37), 40).n))
    var h2 = H(x1, x1, x1.get())
    print("p42", h2.t.make(mkh(45).u.n).get(), T(48).make(50).make(mk(53).get()).own())
    x1 = x1.next()
    print("end")


def f1():
    var x1 = mkh(3).t.copy().make(5).next()
    va(x1^)
    var h2 = H(mkh(7).u, T(9), 12)
    rd(h2.t)
    _ = mkh(14).u.copy()
    var h3 = mkh(mk(16).n)
    var h4 = mkh(mkh(19).u.copy().n)
    rd(mkh(h3.copy().n).t)
    print("end")


def f2():
    rd(mkh(T(3).n).t)
    va(mk(5).copy())
    print("p7", mkh(10).t.get(), mkh(12).u.get())
    var x1 = mkh(14).t
    va(mkh(16).u.make(mk(19).get()))
    ref r2 = mk(22).me()
    print("end")


def f3():
    if mkh(mkh(2).t.n).n > 21:
        print("yes4")
    va(mk(H(mkh(6).t, mkh(8).t, 11).n))
    rd(H(T(14).next(), mkh(17).u.make(19), mkh(21).t.n).u)
    print("p24", num(mkh(27).n), mk(30).make(32).n, mk(34).me().n)
    var x1 = mkh(37).t.make(39).next().copy()
    print("p41", x1.eat(), (x1.get() + H(T(44), T(47), 49).n), 52)
    print("p55", 57, mk(60).make(63).n)
    print("end")


def f4():
    print("p3", (mkh(6).u.n + num(mkh(8).u.get())), H(mkh(10).t, mk(13).me(), mkh(16).t.own()).n)
    if mkh(18).u.eat() > 1:
        print("yes20")
    var x1 = T(23).next()
    va(mk(26).make(29))
    _ = H(mkh(31).t, mk(33).make(36), mkh(39).u.n).t
    if num(T(42).n) > 21:
        print("yes45")
    mix(T(47).copy().make((50 + 52)), mkh(54).t.make(56).copy(), x1.get())
    print("end")


def f5():
    print("p2", mkh(5).u.n, 7, 10)
    var x1 = H(T(12), mk(15), 17).t.next()
    rd(mkh(20).u.next())
    var x2 = x1
    mix(x2, T(23).next().make((26 + 28)).make(x2.get()), H(T(30), mkh(32).t, 35).u.get())
    x2 = x1.me()
    ref r3 = mkh((num(37) + 39)).t
    mix(r3, r3.next(), mk(41).n)
    print("end")


def f6():
    print("p2", H(mk(4), mkh(6).u, 8).n, num(num(10)))
    var h1 = mkh(T(13).n)
    h1.u = mkh(15).u
    var h2 = mkh(17)
    print("p20", h2.u.get(), num(23), T(26).n)
    mix(h2.t, h2.copy().t, T(29).eat())
    print("p31", 33)
    print("end")


def f7():
    va(T(2).make(4))
    _ = H(mkh(6).u, mkh(8).u, 11).t
    va(mkh(13).u)
    print("p15", 18, num(mkh(21).t.get()), mkh(24).u.me().own())
    print("p26", 28)
    _ = mkh(31).u
    va(T(34).make(37))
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
