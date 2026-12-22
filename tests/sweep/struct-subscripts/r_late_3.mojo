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
    var r = R(2)
    var q = RH(2)
    var h1 = H(mkh(q[2].u.n).u.next(), H(T(4), r[q[7].n], 9).t, mkh(12).u.n)
    h1.u = H(h1.u, T(14), 16).u
    T(19).me().next()
    print("b25", q[num(r[22].n)].u.bump())
    var h2 = h1.copy()
    rd(mkh(q[27].n).u)
    print("end")


def f1():
    var r = R(8)
    var q = RH(7)
    r[mk(3).n].n += r[mkh(5).u.n].n
    var x1 = mkh(7).t.next()
    r[mkh(9).t.n].n = r[T(12).n].n
    print("b17", r[mkh(15).t.n].bump())
    var h2 = H(mk(20).me(), x1, x1.n)
    var x3 = mk(23).next().next().me()
    rd(mkh(26).t)
    q[num(29)].t.n += x3.n
    print("end")


def f2():
    var r = R(2)
    var q = RH(3)
    if mk(2).get() > 1:
        print("yes5")
    va(mk(r[7].n).copy().me().copy())
    print("b14", r[(10 + 12)].bump())
    var x1 = H(mkh(16).u, mk(18).next(), mk(20).n).t
    q[mkh(22).u.n].t.n += 25
    _ = mkh(num(27)).t
    print("p29", T(q[32].t.n).get(), q[34].n, q[36].u.n)
    print("end")


def f3():
    var r = R(4)
    var q = RH(2)
    print("b5", r[mkh(3).t.get()].bump())
    if q[mkh(8).n].u.get() > 5:
        print("yes11")
    _ = mkh(mkh(13).u.n).t
    print("p16", r[mk(19).n].n, num(q[21].u.n), mk(23).n)
    print("end")


def f4():
    var r = R(6)
    var q = RH(5)
    var h1 = mkh(q[q[3].u.n].u.n)
    mkh(6).t.get()
    print("p9", h1.n)
    mix(mkh(q[12].t.n).u, mkh(15).u.copy().make(h1.n), 18)
    print("p20", (22 + 24), mkh(27).n)
    print("p29", q[q[32].t.n].t.make(34).next().n, H(h1.copy().u, mk(37), num(q[40].n)).n, num(h1.u.n))
    print("b42", r[h1.copy().n].bump())
    print("p44", mkh(47).t.get(), 50, (mkh(53).u.get() + h1.n))
    print("end")


def f5():
    var r = R(2)
    var q = RH(3)
    rd(H(mkh(q[2].n).t, q[5].t.make(7), q[r[10].n].t.n).u)
    if mk(12).n > 7:
        print("yes15")
    print("b20", q[17].u.bump())
    print("p22", mkh(24).u.n, num(27), mkh(29).n)
    print("p31", mkh(33).t.n, H(mkh(35).t.next(), q[r[37].n].t, mkh(39).t.n).n, H(mkh(41).t, mkh(44).u, 47).t.n)
    r[mkh(50).n].n += mk((53 + 55)).n
    print("end")


def f6():
    var r = R(2)
    var q = RH(1)
    print("p3", mkh(5).u.next().n, 8)
    mix(H(mkh(10).t.next(), mkh(12).u, mk(15).n).t, mkh(18).u.next(), num(q[20].u.n))
    print("b25", r[mkh(22).n].bump())
    rd(H(T(27), mkh(29).u, 31).u)
    va(mkh(q[34].n).t.next())
    mix(mkh(r[36].n).u, T((38 + 41)), mkh(44).t.copy().n)
    print("p47", 50, mk(r[52].n).get())
    var h1 = H(mkh(55).t, mk(58), 60)
    print("end")


def f7():
    var r = R(8)
    var q = RH(1)
    mk(2).next()
    ref r1 = mk((4 + 6)).me()
    var x2 = r1
    rd(T(8))
    rd(x2^)
    q[(10 + 12)].t.n = mkh(15).n
    va(T((18 + 21)))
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
