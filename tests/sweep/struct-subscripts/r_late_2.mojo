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


struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("rdel", self.n)

    def __getitem__(self, i: Int) -> T:
        print("getitem", i)
        return T(self.n + i)

    def __setitem__(mut self, i: Int, v: T):
        print("setitem", i, v.n)
        self.n = v.n


struct RH(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("rdel", self.n)

    def __getitem__(self, i: Int) -> H:
        print("getitem", i)
        return H(T(self.n), T(self.n + 1), i)

    def __setitem__(mut self, i: Int, v: H):
        print("setitem", i, v.t.n, v.u.n, v.n)
        self.n = v.n


def mix(var a: T, b: T, c: Int):
    print("mix", a.n, b.n, c)


def f0():
    var r = R(3)
    var q = RH(9)
    rd(T(3))
    var h1 = mkh(q[5].t.next().n)
    var x2 = mkh(8).u
    ref r3 = mk(mk(11).n).me()
    var x4 = q[mkh(13).n].t
    print("end")


def f1():
    var r = R(8)
    var q = RH(4)
    print("b5", r[mkh(q[3].n).n].bump())
    var x1 = H(q[7].t, mk(10), 12).u
    if r[15].n > 20:
        print("yes17")
    print("p19", 22)
    r[q[25].n].n = q[mkh(28).n].n
    q[31].u.n = (r[q[33].n].n + 35)
    var x2 = mkh(38).u
    if r[41].n > 20:
        print("yes44")
    print("end")


def f2():
    var r = R(9)
    var q = RH(7)
    var h1 = mkh(mkh(2).u.next().n)
    rd(mkh(4).u)
    print("p6", (8 + 11), T(13).get(), mkh(16).n)
    h1.t = mkh(19).t.make(21)
    h1.t = mk(q[24].n).next()
    q[q[r[26].n].t.n].n += mkh(num(28)).n
    print("p31", num(33), (35 + 37))
    var h2 = H(T(39), mkh(41).u, num(44))
    print("end")


def f3():
    var r = R(7)
    var q = RH(6)
    mix(H(q[2].t, mkh(4).u, 6).t, H(T(8), T(10), 13).t, 16)
    print("p19", T(22).n, mkh(24).t.n, mkh(27).n)
    q[mkh(30).n].t = mkh(32).t.make(mk(35).n).copy()
    mkh(r[37].n).t.get()
    va(T(40))
    q[num(43)].t = r[45]
    print("end")


def f4():
    var r = R(3)
    var q = RH(8)
    q[mkh(q[3].n).t.n].t = q[q[5].n].u
    print("b9", q[T(7).n].t.bump())
    ref r1 = mk(mkh(11).n).me()
    rd(T(13).next().next())
    print("p16", mkh(18).n)
    mix(r[num(21)], H(mk(24).next(), r1, mk(26).get()).t, q[T(29).n].t.n)
    var h2 = mkh(31)
    q[num(r[33].n)].n = (35 + 37)
    print("end")


def f5():
    var r = R(3)
    var q = RH(8)
    rd(mkh(2).u.me())
    var x1 = mkh(5).u.me().next()
    print("p8", (10 + r[13].n))
    print("p15", T(q[18].n).next().n, 20, mkh(r[22].n).t.get())
    mix(q[q[r[25].n].u.n].u, q[mkh(27).u.n].t, num(q[30].n))
    var x2 = r[q[32].n].next()
    var x3 = H(q[35].t, mkh(37).t, mkh(40).u.get()).t
    mix(x3, x3, num(mk(43).n))
    print("end")


def f6():
    var r = R(6)
    var q = RH(7)
    print("p3", num(mkh(5).t.me().n), T(mkh(8).n).get())
    mix(H(mk(10), mkh(q[13].n).u, 16).t, mkh(19).t.next(), T(22).next().get())
    print("p25", mkh(27).u.get())
    _ = q[r[29].n].u
    q[(q[32].u.n + 35)].t = mkh(r[38].n).u
    print("p41", T(43).get())
    if mkh(46).u.next().n > 21:
        print("yes48")
    print("end")


def f7():
    var r = R(7)
    var q = RH(6)
    rd(mk(r[3].n).me())
    q[r[5].n].t.n = q[7].u.make(10).get()
    rd(r[r[12].n])
    var x1 = mkh(mkh(15).n).t
    q[mkh(17).u.n].n += H(T(20), mkh(22).u, 24).n
    if num(x1.get()) > 15:
        print("yes26")
    rd(x1)
    rd(x1.me())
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
