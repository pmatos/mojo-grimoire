struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("get", len(xs))
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        print("set", v)
        self.a = v


struct G(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [5]

    def __getitem__(mut self, i: Int) -> Int:
        self.l.append(i)
        print("gget", len(self.l))
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.l[0] = v


struct P(Movable):
    var a: Int
    var b: Int

    def __init__(out self, a: Int, b: Int):
        self.a = a
        self.b = b
        print("P", a, b)


struct Q(Movable):
    def __init__(out self):
        pass

    def m(self, a: Int, b: Int):
        print(a, b)


def two(a: Int, b: Int):
    print(a, b)


def lst(a: Int, b: List[Int]):
    print(a, b)


def eatv(var a: Int, var b: Int):
    print(a, b)


def inca(mut a: Int, b: Int):
    a += b
    print(a, b)


def incb(a: Int, mut b: Int):
    b += a
    print(a, b)


def idr(ref x: Int) -> ref[x] Int:
    return x


def f(a: Int) -> Int:
    return a


struct MA(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("aget", len(xs))
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        xs.append(2)
        print("aset", v, len(xs))
        self.a = v


struct MN(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        print("nget", len(xs))
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v


struct T(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


struct MT(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut ts: List[T]) -> Int:
        ts.append(T(9))
        print("tget", len(ts))
        return 0

    def __setitem__(mut self, mut ts: List[T], v: Int):
        self.a = v


struct MP(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut ps: List[P]) -> Int:
        ps.append(P(8, 8))
        print("pget", len(ps))
        return 0

    def __setitem__(mut self, mut ps: List[P], v: Int):
        self.a = v


def mixv(mut a: Int, var b: Int):
    a += b
    print(a, b)


def inct(a: T, mut b: Int):
    print(a.n, b)


def incp(a: P, mut b: Int):
    print(a.a, b)


def trio(a: Int, var b: Int, c: Int):
    print(a, b, c)


def trio2(a: Int, b: Int, c: Int):
    print(a, b, c)


def lst2(b: List[Int], a: Int):
    print(b, a)


struct PS(Copyable, Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def show(self, b: Int):
        print(self.a, b)

    def bump(mut self, b: Int):
        self.a += b
        print(self.a, b)


struct MPS(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut pss: List[PS]) -> Int:
        pss.append(PS(7))
        print("psget", len(pss))
        return 0

    def __setitem__(mut self, mut pss: List[PS], v: Int):
        self.a = v


def rai() raises -> Int:
    raise Error("boom")


def two_r(a: Int, b: Int) -> Int:
    return a + b


def eatv_r(var a: Int, var b: Int) -> Int:
    return a + b


def ln(a: List[Int]) -> Int:
    return len(a)


struct SL(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [0]

    def __getitem__(self, i: Int) -> List[Int]:
        return self.l.copy()

    def __setitem__(mut self, i: Int, v: List[Int]):
        print("slset", v)
        self.l = v.copy()


@fieldwise_init
struct PF(Movable):
    var a: Int
    var s: String
    var t: T


@fieldwise_init
struct PI(Movable):
    var a: Int
    var b: Int


struct TM(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def meth_r(self, a: Int, b: Int):
        print(a, b)

    def meth_m(self, mut a: Int, b: Int):
        print(a, b)

    def meth_v(self, var a: Int, var b: Int):
        print(a, b)

    def meth_s(self, a: String, b: Int):
        print(a, b)


struct MS(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut ss: List[String]) -> Int:
        ss.append("z")
        print("sget", len(ss))
        return 0

    def __setitem__(mut self, mut ss: List[String], v: Int):
        self.a = v


struct TT(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def rd(self, b: Int):
        print(self.n, b)

    def mu(mut self, b: Int):
        self.n += b
        print(self.n, b)


struct MTT(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut tts: List[TT]) -> Int:
        tts.append(TT(9))
        print("ttget", len(tts))
        return 0

    def __setitem__(mut self, mut tts: List[TT], v: Int):
        self.a = v


@fieldwise_init
struct PS2(Movable):
    var s: String
    var a: Int


@fieldwise_init
struct PT2(Movable):
    var t: T
    var a: Int


@fieldwise_init
struct PP2(Movable):
    var p: P
    var a: Int


struct ML(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> List[Int]:
        xs.append(5)
        print("mlget", len(xs))
        return [7]

    def __setitem__(mut self, mut xs: List[Int], v: List[Int]):
        print("mlset", v)


struct G2(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int, j: Int) -> Int:
        print("g2get", i, j)
        return i + j

    def __setitem__(mut self, i: Int, j: Int, v: Int):
        self.a = v


struct GV(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, var i: Int, var j: Int) -> Int:
        print("gvget", i, j)
        return i + j

    def __setitem__(mut self, var i: Int, var j: Int, v: Int):
        self.a = v


def main():
    var m = M()
    var g = G()
    var q = Q()
    var xs: List[Int] = [3]
    var ys: List[Int] = [4, 6]
    var ma = MA()
    var mn = MN()
    var mt = MT()
    var mp = MP()
    var ts: List[T] = [T(1)]
    var ps: List[P] = [P(2, 3)]
    var gv = GV()
    var y = gv[xs[0], m[xs]]
    print(y)
    print(len(xs), len(ys), len(ts), len(ps))
