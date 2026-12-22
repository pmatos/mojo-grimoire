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
    if r[q[3].n].n > 17:
        print("yes5")
    print("p8", q[mkh(q[10].t.n).u.n].t.n, T(12).n)
    mkh(15).t.next()
    q[mk(18).get()].t.n += 20
    r[23].n += q[26].n
    print("b31", r[mkh(29).t.n].bump())
    print("end")


def f1():
    var r = R(5)
    var q = RH(9)
    ref r1 = H(mk(3), mkh(5).u, 7).t
    r[T(10).n].n += r[(13 + 15)].n
    mix(T(17).next(), mkh(20).t, num(22))
    va(mkh(25).t.next().next())
    q[q[27].t.n].u.n = mkh(29).n
    print("p32", mkh(35).u.copy().get())
    if q[37].n > 5:
        print("yes40")
    print("end")


def f2():
    var r = R(2)
    var q = RH(1)
    q[num(3)].t.n = r[mkh(5).t.get()].n
    va(r[mkh(7).u.n])
    ref r1 = mk(num(H(r[9], mkh(11).t, 14).n)).me()
    var h2 = mkh(r[r1.get()].n)
    r[17].next().get()
    ref r3 = mkh(20).u
    r[T(r[22].n).get()].n += 24
    print("p27", 29)
    print("end")


def f3():
    var r = R(9)
    var q = RH(6)
    mix(mkh(2).t.make(4).next().next(), H(mkh(7).u, mkh(10).t, r[13].n).u, (mk(r[q[r[15].n].n].n).next().get() + q[18].t.n))
    print("p20", (num(22) + q[r[25].n].t.n), mk(28).next().get())
    mix(H(mkh(30).u, mkh(33).t, 36).t, mkh(39).t, q[41].u.get())
    print("p44", mkh(47).u.n, H(mkh(50).u, T(53), 56).u.n)
    print("p59", q[62].t.n, mkh(64).n)
    rd(mkh(num(67)).u)
    _ = T(num(70))
    print("end")


def f4():
    var r = R(3)
    var q = RH(5)
    r[num(3)].n = mkh(6).u.next().get()
    mix(H(mkh(9).u, mkh(12).t, q[15].u.n).t, H(mkh(r[18].n).t, mkh(20).t, num(22)).u, 25)
    ref r1 = H(mk(q[27].t.n), mkh(30).u, 32).u
    print("b36", q[num(34)].u.bump())
    var x2 = r[T(38).n]
    rd(x2^)
    print("p40", (T(43).n + num(45)), r[47].next().n)
    print("end")


def f5():
    var r = R(6)
    var q = RH(1)
    va(mkh(q[q[r[2].n].n].n).t)
    mix(mkh(num(4)).u, T(H(mkh(q[q[6].n].u.n).u, mk(9), 12).n), 15)
    q[r[18].n].n += (21 + 23)
    q[num(25)].t.n = num(H(q[28].u, mkh(30).u, 33).n)
    q[mkh(36).n].u.n = q[mkh(38).n].n
    print("p40", q[q[42].t.n].t.get())
    q[(45 + 47)].n = mkh(50).u.me().get()
    print("p53", mkh(mkh(56).t.get()).n, H(mk(59), mkh(62).u, 65).u.get(), q[T(67).get()].t.n)
    print("end")


def f6():
    var r = R(1)
    var q = RH(7)
    var x1 = mkh(q[2].t.n).u
    q[mk(5).n].t.n = r[mk(7).n].n
    print("p10", num(mkh(13).n))
    var x2 = T((16 + 19))
    print("b24", r[mkh(22).n].bump())
    va(mk(27))
    print("p30", T(33).n, num(35), mkh(37).n)
    print("end")


def f7():
    var r = R(4)
    var q = RH(1)
    var h1 = mkh(3)
    print("b7", r[num(5)].bump())
    var h2 = h1.copy()
    q[h1.t.n].n += 9
    print("p12", H(q[14].u, r[17], 19).n, q[num(22)].t.n, (T(25).n + num(28)))
    var h3 = h1.copy()
    q[mkh(31).u.n].n = r[mkh(33).n].n
    var x4 = h2.copy().t.next()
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
