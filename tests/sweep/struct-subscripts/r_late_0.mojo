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
    var q = RH(5)
    q[q[2].n].n += (q[T(4).n].n + q[6].t.get())
    mix(mkh((9 + 11)).u, H(q[13].u, T(16), 18).u.next(), mkh(q[20].n).t.next().get())
    rd(r[22])
    rd(mkh(25).u.copy())
    mix(r[mkh(27).u.n], T(29).copy(), H(mkh(31).u, mk(q[33].n), 35).n)
    mix(H(mkh(38).t, mkh(40).t, q[q[42].n].n).t, T(mkh(q[45].u.n).t.get()), mkh(48).u.me().n)
    print("p51", q[54].n, r[56].n, mkh(q[q[58].n].t.n).n)
    print("b63", r[61].bump())
    print("end")


def f1():
    var r = R(2)
    var q = RH(4)
    q[3].n = mkh(5).u.n
    rd(H(mkh(8).t, mkh(11).t, q[14].t.n).t)
    q[mkh(16).u.get()].t.n = mk(19).n
    var x1 = r[21].next()
    rd(H(mkh(24).u, T(27), 30).t)
    q[33].u.n = q[36].t.copy().get()
    print("end")


def f2():
    var r = R(2)
    var q = RH(8)
    mk(3).copy().get()
    va(T(mkh(6).t.n))
    q[(8 + 11)].t.n += H(mk(13), q[15].u.me(), (18 + 21)).n
    print("p24", mkh(26).n, num(28))
    ref r1 = H(r[30].next(), mkh(32).t.next().copy(), H(mkh(34).t, mkh(36).t, 39).n).t
    q[mkh(r[q[42].u.n].n).u.n].t.n += T(44).n
    var x2 = H(mk(46), mk(48), num(50)).t
    print("end")


def f3():
    var r = R(8)
    var q = RH(2)
    r[num(3)].n += mkh(6).t.copy().get()
    print("b14", q[(9 + 12)].t.bump())
    var h1 = H(mkh(17).t, r[20], num(22))
    h1.copy().t.get()
    rd(h1.u)
    q[h1.u.n].t.n = mkh(24).t.next().n
    q[q[26].n].t.n = (r[28].n + 31)
    print("p33", h1.copy().n)
    print("end")


def f4():
    var r = R(5)
    var q = RH(4)
    print("p2", mkh(5).t.get())
    print("p7", H(T(10), mk(13), 15).n, 17, num(num(19)))
    r[r[21].n].n = 23
    print("b29", q[num(26)].u.bump())
    print("p32", 34, r[37].n)
    q[(39 + q[42].u.n)].u.n = q[45].n
    rd(mk(48).next())
    var h1 = H(T(51), T(53), 55)
    print("end")


def f5():
    var r = R(3)
    var q = RH(4)
    mix(mkh(3).t.make(mkh(6).n).next(), H(mkh(9).t, r[11], 14).u, num((mkh(16).n + T(19).n)))
    mkh(21).u.next().get()
    mix(mkh(23).u, mkh(r[25].n).u, mkh(28).n)
    rd(H(mkh(30).u, mkh(32).u, (35 + 38)).t)
    q[mkh(41).n].t.n += H(q[43].t, T(q[46].u.n), 48).u.n
    mix(mkh(51).u, q[53].u, T(55).n)
    _ = mk(58).next()
    mix(T(q[r[r[q[61].u.n].n].n].t.n).copy(), T(64), q[67].u.n)
    print("end")


def f6():
    var r = R(6)
    var q = RH(1)
    _ = r[T(3).get()]
    mix(mkh(5).u, mkh(8).t, num(11))
    print("b17", r[num(14)].bump())
    q[q[19].n].t.n = num(r[21].n)
    var h1 = H(mkh(23).t, T(q[q[25].n].n).me(), q[27].t.n)
    var x2 = h1.u.next()
    print("end")


def f7():
    var r = R(5)
    var q = RH(3)
    q[T(3).get()].n = 6
    print("p8", H(mkh(11).t, q[13].u.copy(), r[15].n).n, mkh(17).t.next().n)
    var h1 = H(mkh(19).t, H(mk(21), mkh(23).t, 25).u, num(r[27].get()))
    h1.t = mkh(29).t
    print("b34", q[mk(32).n].t.bump())
    var x2 = mkh(37).u
    rd(x2^)
    r[num(39)].n += h1.copy().n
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
