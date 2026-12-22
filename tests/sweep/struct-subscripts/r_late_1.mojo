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
    var r = R(7)
    var q = RH(3)
    va(mkh(2).u.me())
    var x1 = mkh(4).t
    va(mkh(6).t)
    q[mk(9).n].u.n = r[q[12].n].n
    rd(mkh(14).t)
    r[mkh(17).u.get()].n += num(r[q[20].t.n].n)
    q[22].t.n += 25
    print("end")


def f1():
    var r = R(9)
    var q = RH(2)
    _ = mkh(3).u.me()
    print("p5", num(mkh(8).u.n), r[mkh(11).n].n)
    rd(mkh(13).u)
    rd(mkh(16).u)
    print("b21", q[r[19].n].u.bump())
    q[23].n = T(26).n
    print("b32", q[r[29].n].t.bump())
    print("end")


def f2():
    var r = R(8)
    var q = RH(5)
    var x1 = mk(3)
    mix(r[q[6].n].next(), q[8].u, mkh(10).t.get())
    print("p13", num(15), mk(17).n, (20 + 23))
    ref r2 = mk(mk(25).get()).me()
    r[T(28).n].n += q[31].n
    print("b35", q[T(33).n].u.bump())
    print("p37", num((40 + q[42].n)), q[mkh(45).n].u.n)
    q[num(q[47].u.n)].t.n += q[(50 + 53)].t.get()
    print("end")


def f3():
    var r = R(4)
    var q = RH(6)
    print("p3", T(5).n, num(7), mkh(9).n)
    _ = mkh(12).t
    rd(mkh(14).t.make(17))
    mix(mkh(q[20].n).t.copy(), mkh(q[23].n).t, q[(25 + 27)].n)
    ref r1 = H(mkh(q[29].u.n).u, q[32].t.next(), num(35)).u
    print("end")


def f4():
    var r = R(8)
    var q = RH(2)
    var x1 = T(q[3].u.n).next().me()
    if H(mkh(6).u, T(8), 11).t.get() > 19:
        print("yes13")
    mkh(r[16].n).t.next()
    q[T(18).n].t.n += x1.n
    var h2 = mkh(mkh(21).n)
    rd(h2.u.next().copy())
    mix(T(23).copy(), x1, (25 + 27))
    q[h2.copy().n].t.n = r[h2.n].get()
    print("end")


def f5():
    var r = R(6)
    var q = RH(4)
    print("p3", H(mkh(q[6].u.n).u, mkh(8).u.next(), num(10)).n, 12)
    print("p15", (18 + 20), mkh(23).u.n, num(25))
    print("p28", num(30), T(33).get())
    var h1 = mkh(r[35].n)
    h1.t = r[(38 + 41)]
    q[mk(43).n].u.n = mk(46).next().n
    _ = r[mkh(49).u.n]
    print("end")


def f6():
    var r = R(6)
    var q = RH(4)
    mix(T(3).next(), mkh(6).u, 9)
    q[mk(12).n].t.n += mkh(14).n
    rd(mkh(q[17].n).u)
    print("p19", mkh(21).t.copy().me().get())
    r[num(23)].n = q[(26 + r[28].n)].n
    r[num(30)].n += H(mk(32), T(35).me(), 38).n
    print("end")


def f7():
    var r = R(1)
    var q = RH(8)
    print("p3", q[mkh(5).u.get()].u.n, H(mkh(7).t, q[10].u, q[12].u.n).t.get())
    var x1 = H(q[15].t, T(18), 21).t
    _ = mkh(23).t.next()
    var h2 = H(T(26), mk(28), 30)
    mkh(h2.n).t.get()
    var x3 = mkh(33).t
    r[mkh(36).t.n].n += x3.get()
    var h4 = H(r[39], x3, q[41].t.n)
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
