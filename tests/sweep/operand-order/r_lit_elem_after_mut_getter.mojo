struct D(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        print("mk", n)

    def __del__(deinit self):
        print("del", self.n)


struct C(Copyable, Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __del__(deinit self):
        print("cdel", self.n)


struct MI(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("miget", i)
        return i

    def __setitem__(mut self, ref i: Int, v: Int):
        print("miset", i, v)
        self.a = v


struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("get", len(xs))
        return len(xs)

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        print("set", v)
        self.a = v


struct GI(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("giget", i)
        return i

    def __setitem__(mut self, mut i: Int, v: Int):
        i += 100
        print("giset", i, v)
        self.a = v


struct GI2(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int, j: Int) -> Int:
        print("gi2get", i, j)
        return i + j

    def __setitem__(mut self, mut i: Int, mut j: Int, v: Int):
        i += 100
        j += 1000
        print("gi2set", i, j, v)
        self.a = v


struct GIX(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("girget", i)
        return i

    def __setitem__(mut self, mut i: Int, v: Int):
        i += 100
        print("girset", i, v)
        self.a = v


struct GRI(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> ref[i] Int:
        print("griget", i)
        return i

    def __setitem__(mut self, ref i: Int, v: Int):
        self.a = v


struct S(Movable):
    var f: Int
    var g: Int

    def __init__(out self, f: Int):
        self.f = f
        self.g = 0


struct W(Movable):
    var a: Int
    var l: List[Int]

    def __init__(out self):
        self.a = 0
        self.l = [1, 2]

    def bump(self, mut a: Int):
        a += 1
        print("wbump", a)

    def mbump(mut self, mut a: Int):
        a += 1
        self.a += 1
        print("wmbump", a)

    def get(self) -> Int:
        return self.a

    def seta(mut self, v: Int):
        self.a = v


def bump(mut a: Int):
    a += 1
    print("bump", a)


def grow(mut l: List[Int]) -> Int:
    l.append(4)
    return len(l)


def f(a: Int) -> Int:
    print("f", a)
    return a


def two(a: Int, b: Int):
    print(a, b)


def mkd(n: Int) -> D:
    return D(n)


def boom(n: Int) raises -> Int:
    if n > 0:
        raise Error("boom")
    return n


struct GS(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, k: String) -> Int:
        print("gsget", k)
        return 1

    def __setitem__(mut self, k: String, v: Int):
        print("gsset", k, v)
        self.a = v




struct GRN(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> ref[i] Int:
        print("grnget", i)
        return i


struct MR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int]) -> Int:
        print("mrget", len(l), l[0])
        return l[0]

    def __setitem__(mut self, ref l: List[Int], v: Int):
        self.a = v


struct HI(Movable):
    var v: Int

    def __init__(out self):
        self.v = 7

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("higet", i)
        return self.v

    def __setitem__(mut self, mut i: Int, v: Int):
        i += 10
        print("hiset", i, v)
        self.v = v


struct GL(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, l: List[Int]) -> Int:
        print("glget", len(l))
        return l[0]

    def __setitem__(mut self, mut l: List[Int], v: Int):
        l.append(v)
        print("glset", len(l), v)
        self.a = v


struct SM(Movable):
    var a: Int

    def __init__(out self, mut a: Int):
        a += 1
        self.a = a
        print("sm", a)


def idr(ref x: Int) -> ref[x] Int:
    return x


def fl(l: List[Int]):
    print("fl", len(l), l[0])


def fll(l: List[List[Int]]):
    print("fll", len(l), len(l[0]))


def fl2(l: List[Int], a: Int):
    print("fl2", len(l), l[0], a)


def inca(mut a: Int, b: Int):
    a += 1
    print("inca", a, b)

def h(k: Int, mut km: Int, rg: GI, mut mg: GI, rgr: GRI, mut mgr: GRI, rxs: List[Int], mut mxs: List[Int]) raises:
    var g = GI()
    var vk = 1
    var gr = GRI()
    var gl = GL()
    var m = M()
    var mr = MR()
    var xs: List[Int] = [1, 2]
    var hi = HI()
    var s = S(4)
    var w = W()
    inca(m[xs], [xs[0]])
    print(vk, km, xs[0], mxs[0], len(mxs), hi.v, len(xs), w.a, s.f)

def main() raises:
    var km = 1
    var mg = GI()
    var mgr = GRI()
    var mxs: List[Int] = [1, 2]
    h(1, km, GI(), mg, GRI(), mgr, [1, 2], mxs)
    print(km, mxs[0])
    print("end")
