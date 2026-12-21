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




struct MR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int]) -> Int:
        print("mrget", len(l))
        return 0

    def __setitem__(mut self, ref l: List[Int], v: Int):
        self.a = v


struct MRR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, l: List[Int]) -> Int:
        print("mrrget", len(l))
        return 0

    def __setitem__(mut self, l: List[Int], v: Int):
        self.a = v


struct MI(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("miget", i)
        return 0

    def __setitem__(mut self, ref i: Int, v: Int):
        self.a = v




struct MR2(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int, ref l: List[Int]) -> Int:
        print("mr2get", i, len(l))
        return 0

    def __setitem__(mut self, i: Int, ref l: List[Int], v: Int):
        self.a = v


struct MR3(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int], i: Int) -> Int:
        print("mr3get", len(l), i)
        return 0

    def __setitem__(mut self, ref l: List[Int], i: Int, v: Int):
        self.a = v


struct ML(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[List[Int]]) -> Int:
        print("mlget", len(l))
        return 0

    def __setitem__(mut self, ref l: List[List[Int]], v: Int):
        self.a = v


struct MRN(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int]) -> Int:
        print("mrnget", len(l))
        return 0


struct MRX(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int]) raises -> Int:
        print("mrxget", len(l))
        if len(l) > 5:
            raise Error("x")
        return 0

    def __setitem__(mut self, ref l: List[Int], v: Int):
        self.a = v


def lm(a: Int, mut b: List[Int]):
    b.append(a)
    print(a, len(b))


def ml(mut b: List[Int], a: Int):
    b.append(a)
    print(a, len(b))


def rd(a: Int, b: List[Int]):
    print(a, len(b))


def mkint(a: Int) raises -> Int:
    if a > 100:
        raise Error("big")
    return a




def fr(ref l: List[Int], a: Int):
    print(len(l), a)


def fr2(a: Int, ref l: List[Int]):
    print(len(l), a)




@fieldwise_init
struct MS(Copyable, Movable):
    var a: Int

    def __getitem__(self, ref l: List[Int]) -> Int:
        print("msget", self.a, len(l))
        return self.a

    def __setitem__(mut self, ref l: List[Int], v: Int):
        self.a = v


struct MSL(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut l: List[MS]) -> Int:
        l.append(MS(9))
        print("mslget", len(l))
        return 0

    def __setitem__(mut self, mut l: List[MS], v: Int):
        self.a = v


struct MIM(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut i: Int) -> Int:
        i += 10
        print("mimget", i)
        return i

    def __setitem__(mut self, mut i: Int, v: Int):
        i += 100
        print("mimset", i, v)
        self.a = v


struct MIMG(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut i: Int) -> Int:
        i += 10
        print("mimgget", i)
        return i


struct MIRG(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("mirgget", i)
        return i


struct MIV(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, var i: Int) -> Int:
        i += 1
        print("mivget", i)
        return i

    def __setitem__(mut self, var i: Int, v: Int):
        print("mivset", i, v)
        self.a = v


struct MIP(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("mipget", i)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        print("mipset", i, v)
        self.a = v


struct MSR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref s: String) -> Int:
        print("misget", s)
        return 0

    def __setitem__(mut self, ref s: String, v: Int):
        self.a = v


struct MIRet(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> ref[i] Int:
        print("miretget", i)
        return i


struct MIStr(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> String:
        print("mistrget", i)
        return String("ab")

    def __setitem__(mut self, ref i: Int, v: String):
        print("mistrset", i, v)


def bump(mut a: Int):
    a += 1
    print("bump", a)


def rdi(ref a: Int):
    print("rdi", a)


@fieldwise_init
struct PP(Copyable, Movable):
    var n: Int

    def inc(mut self):
        self.n += 1
        print("inc", self.n)


struct MPP(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> PP:
        print("mppget", i)
        return PP(i)

    def __setitem__(mut self, ref i: Int, v: PP):
        print("mppset", i, v.n)


struct MA1(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("ma1get", i)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        print("ma1set", i, v)
        self.a = v


struct MA2(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("ma2get", i)
        return i

    def __setitem__(mut self, ref i: Int, v: Int):
        print("ma2set", i, v)
        self.a = v


struct MRM(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, ref i: Int) -> ref[self] Int:
        print("mrmget", i)
        return self.a


struct MX(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("mxget", i)
        return i

    def __setitem__(mut self, mut i: Int, v: Int):
        i += 100
        print("mxset", i, v)
        self.a = v


struct MXL(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int]) -> Int:
        print("mxlget", len(l))
        return 0

    def __setitem__(mut self, mut l: List[Int], v: Int):
        l.append(v)
        print("mxlset", len(l), v)
        self.a = v


struct R(TrivialRegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __radd__(self, lhs: Int) -> Int:
        print("radd", lhs)
        return lhs + self.n

    def __add__(self, rhs: Int) -> Int:
        print("add", rhs)
        return rhs + self.n


struct GR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> R:
        xs.append(1)
        print("grget", len(xs))
        return R(0)

    def __setitem__(mut self, mut xs: List[Int], v: R):
        self.a = v.n


struct GI(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("giget", len(xs))
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v


struct ST(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> List[Int]:
        print("stget", i)
        return [i]

    def __setitem__(mut self, i: Int, v: List[Int]):
        print("stset", i, len(v))
        self.a = i


struct STR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> List[Int]:
        print("strget", i)
        return [i]

    def __setitem__(mut self, i: Int, v: List[Int]):
        print("strset", i, len(v))
        self.a = i


@fieldwise_init
struct W(Copyable, Movable):
    var n: Int

    def show(self, a: Int):
        print("show", self.n, a)

    def bump(mut self, a: Int):
        self.n += a
        print("bump", self.n)

    def val(self) -> Int:
        print("val", self.n)
        return self.n

    def take(var self, a: Int):
        print("take", self.n, a)

    def __radd__(self, lhs: Int) -> Int:
        print("wradd", self.n, lhs)
        return lhs

    def __add__(self, rhs: Int) -> Int:
        print("wadd", self.n, rhs)
        return rhs


@fieldwise_init
struct WT(TrivialRegisterPassable):
    var n: Int

    def show(self, a: Int):
        print("wtshow", self.n, a)


struct GW(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut l: List[W]) -> Int:
        l.append(W(7))
        print("gwget", len(l))
        return 0

    def __setitem__(mut self, mut l: List[W], v: Int):
        self.a = v


struct GWT(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut l: List[WT]) -> Int:
        l.append(WT(7))
        print("gwtget", len(l))
        return 0

    def __setitem__(mut self, mut l: List[WT], v: Int):
        self.a = v


struct SN(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> List[List[Int]]:
        return [[i]]

    def __setitem__(mut self, i: Int, v: List[List[Int]]):
        print("snset", i, len(v))
        self.a = i


struct GV(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> W:
        xs.append(1)
        print("gvget", len(xs))
        return W(3)

    def __setitem__(mut self, mut xs: List[Int], v: W):
        self.a = v.n


struct SL(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2]

    def __getitem__(mut self, i: Int) -> Int:
        self.l.append(i)
        print("slget", len(self.l))
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.l[0] = v


def rl(a: List[Int], b: Int):
    print(len(a), b)


def rr(ref a: Int, b: Int):
    print(a, b)


def rv(a: Int, b: Int) -> Int:
    return a + b


def run():
    var m = M()
    var mr = MR()
    var mrr = MRR()
    var mi = MI()
    var g = G()
    var sl = SL()
    var mx = MX()
    var mxl = MXL()
    var mim = MIM()
    var gr = GR()
    var gi = GI()
    var r = R(1)
    var st = ST()
    var str_ = STR()
    var mip = MIP()
    var mr2 = MR2()
    var mr3 = MR3()
    var zs: List[Int] = [0, 0, 0, 0, 0]
    var ws: List[W] = [W(1), W(2)]
    var wts: List[WT] = [WT(1), WT(2)]
    var gw = GW()
    var gwt = GWT()
    var sn = SN()
    var gv = GV()
    var xs: List[Int] = [3]
    var ys: List[Int] = [4, 6]
    var ls: List[List[Int]] = [[1], [2]]
    var k = 5
    _ = mr.a + mrr.a + mi.a + g.l[0] + sl.l[0] + xs[0] + ys[0] + ls[0][0] + k + mx.a + mxl.a + mim.a + gr.a + gi.a + r.n + st.a + str_.a + mip.a + mr2.a + mr3.a + zs[0] + ws[0].n + wts[0].n + gw.a + gwt.a + sn.a + gv.a
    mx[gi[ys]] = 1
    print(len(ys))

def main() raises:
    run()
