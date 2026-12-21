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



struct D(Copyable, Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        print("D", n)

    def __deinit__(deinit self):
        print("del", self.n)


struct MD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> Int:
        print("mdget", d.n)
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        print("mdset", d.n, v)
        self.a = v


struct MDL(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[D]) -> Int:
        print("mdlget", len(l))
        return len(l)

    def __setitem__(mut self, ref l: List[D], v: Int):
        print("mdlset", len(l), v)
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


def mkd(n: Int) -> D:
    return D(n)


def twod(a: Int, b: D):
    print("twod", a, b.n)


struct MXR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) raises -> Int:
        print("mxrget", i)
        if i > 3:
            raise Error("big")
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.a = v


struct MDR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) raises -> Int:
        print("mdrget", d.n)
        if d.n > 3:
            raise Error("big")
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        self.a = v


def dd2(a: D, b: Int):
    print("dd2", a.n, b)


def d3(a: Int, b: D, c: Int):
    print("d3", a, b.n, c)


struct GDD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, d: D) -> D:
        print("gddget", d.n)
        return D(d.n + 10)

    def __setitem__(mut self, d: D, v: D):
        self.a = v.n


struct MDV(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> Int:
        print("mdvget", d.n)
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        self.a = v


def peek(d: D) -> Int:
    print("peek", d.n)
    return d.n


def run() raises:
    var m = M()
    var mr = MR()
    var mi = MI()
    var mim = MIM()
    var miv = MIV()
    var mip = MIP()
    var msr = MSR()
    var mistr = MIStr()
    var mpp = MPP()
    var ma1 = MA1()
    var ma2 = MA2()
    var mrm = MRM()
    var g = G()
    var xs: List[Int] = [3]
    var ys: List[Int] = [4, 6]
    var k = 5
    var s = String("hi")
    _ = mr.a + mi.a + mim.a + miv.a + mip.a + msr.a + mistr.a + mpp.a + ma1.a + ma2.a + mrm.a + m.a + g.l[0] + xs[0] + ys[0] + k + s.byte_length()
    var md = MD()
    var gdd = GDD()
    var dv = D(4)
    two(md[gdd[dv]], peek(dv))
    print("end")

def main() raises:
    run()
