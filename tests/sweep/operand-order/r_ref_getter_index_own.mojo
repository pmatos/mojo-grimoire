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


struct GLN(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[D]) -> Int:
        print("glnget", len(l))
        return len(l)

    def __setitem__(mut self, ref l: List[D], v: Int):
        print("glnset", len(l), v)
        self.a = v


struct GRD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> Int:
        print("grdget", d.n)
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        print("grdset", d.n, v)
        self.a = v


struct GDD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, d: D) -> D:
        print("gddget", d.n)
        return D(d.n + 10)

    def __setitem__(mut self, d: D, v: D):
        self.a = v.n


struct GDDR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> D:
        print("gddrget", d.n)
        return D(d.n + 10)

    def __setitem__(mut self, ref d: D, v: D):
        self.a = v.n


struct H(Movable):
    var d: D

    def __init__(out self, n: Int):
        self.d = D(n)

    def __getitem__(ref self, i: Int) -> ref[self] D:
        print("hget", i)
        return self.d

    def __setitem__(mut self, i: Int, var v: D):
        self.d = v^

    def __deinit__(deinit self):
        print("hdel", self.d.n)


struct GG(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("ggget", i)
        return i + 1

    def __setitem__(mut self, ref i: Int, v: Int):
        print("ggset", i, v)
        self.a = v


def peek(d: D) -> Int:
    print("peek", d.n)
    return d.n


def f(a: Int) -> Int:
    print("f", a)
    return a


def two(a: Int, b: Int):
    print(a, b)


struct GRet(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> ref[d] D:
        print("gretget", d.n)
        return d

    def __setitem__(mut self, ref d: D, v: Int):
        self.a = v


struct HG(Movable):
    var d: D

    def __init__(out self, n: Int):
        self.d = D(n)

    def __getitem__(self, ref d: D) -> Int:
        print("hgget", self.d.n, d.n)
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        pass

    def __deinit__(deinit self):
        print("hgdel", self.d.n)


def main():
    var g = GRD()
    var gr = GRet()
    var d = D(3)
    two(g[gr[d]], g[gr[d]])
    print("end")
