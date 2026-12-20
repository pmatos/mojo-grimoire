struct D(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def mkd(n: Int) -> D:
    print("mk", n)
    return D(n)


def boom(n: Int) raises -> Int:
    print("boom", n)
    if n > 3:
        raise Error("big")
    return n


def bd(n: Int) raises -> D:
    print("bd", n)
    if n > 3:
        raise Error("bigd")
    return D(n)


def r2(a: D, b: Int):
    print("r2", a.n, b)


def r3(a: D, b: D, c: Int):
    print("r3", a.n, b.n, c)


def v2(var a: D, b: Int):
    print("v2", a.n, b)


def v3(var a: D, var b: D, c: Int):
    print("v3", a.n, b.n, c)


def m2(mut a: D, b: Int):
    print("m2", a.n, b)


def f2(ref a: D, b: Int):
    print("f2", a.n, b)


def rd(a: D, b: D):
    print("rd", a.n, b.n)


def id(a: D) -> D:
    print("id", a.n)
    return D(a.n + 10)


def r2r(a: D, b: Int) raises:
    print("r2r", a.n, b)


struct S(Movable):
    var x: D

    def __init__(out self, a: D, b: Int):
        print("S", a.n, b)
        self.x = D(a.n + 50)

    def m(self, a: D, b: Int):
        print("S.m", self.x.n, a.n, b)

    def mv(mut self, var a: D, b: Int):
        print("S.mv", self.x.n, a.n, b)


struct SR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) raises -> Int:
        print("srget", i)
        if i > 3:
            raise Error("srbig")
        return i

    def __setitem__(mut self, i: Int, v: Int):
        print("srset", i, v)
        self.a = v


struct GD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> D:
        print("gdget", i)
        return D(i)

    def __setitem__(mut self, i: Int, v: D):
        print("gdset", i, v.n)


struct GR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, d: D) raises -> Int:
        print("grget", d.n)
        if d.n > 3:
            raise Error("grbig")
        return d.n

    def __setitem__(mut self, d: D, v: Int):
        print("grset", d.n, v)
        self.a = v


def rid(ref d: D) -> ref[d] D:
    return d


def rid2(ref d: D, b: Int) -> ref[d] D:
    print("rid2", d.n, b)
    return d


def rid2r(ref d: D, b: Int) raises -> ref[d] D:
    print("rid2r", d.n, b)
    if b > 3:
        raise Error("ridbig")
    return d


def lrx(l: List[D]) -> Int:
    return len(l)


struct GDV(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, d: D) -> D:
        print("gdvget", d.n)
        return D(d.n + 10)

    def __setitem__(mut self, d: D, v: D):
        print("gdvset", d.n, v.n)


struct GDR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) raises -> D:
        print("gdrget", i)
        if i > 3:
            raise Error("gdrbig")
        return D(i)

    def __setitem__(mut self, i: Int, v: D):
        print("gdrset", i, v.n)


def lr(l: List[D], b: Int):
    print("lr", len(l), b)


def f(a: Int) -> Int:
    return a


def g2x(a: D, b: Int) -> Int:
    return a.n + b


def rdd(a: D, b: D) -> D:
    return D(a.n + b.n)


def run(var p: D) raises:
    var a = D(7)
    r2(mkd(1), boom(5))
    print(a.n, p.n)

def main():
    try:
        run(D(50))
    except e:
        print("caught", e)
    print("end")
