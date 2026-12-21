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


struct D(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct H(Movable):
    var d: D

    def __init__(out self, n: Int):
        self.d = D(n)

    def __getitem__(ref self, i: Int) -> ref[self] D:
        print("hget", i)
        return self.d

    def __setitem__(mut self, i: Int, var v: D):
        print("hset", i, v.n)
        self.d = v^


struct HM(Movable):
    var d: D

    def __init__(out self, n: Int):
        self.d = D(n)

    def __getitem__(mut self, i: Int) -> ref[self] D:
        print("hmget", i)
        self.d.n += 1
        return self.d

    def __setitem__(mut self, i: Int, var v: D):
        print("hmset", i, v.n)
        self.d = v^


struct HI(Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("higet", i, self.a)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("hiset", i, v)
        self.a = v


struct HL(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [7]

    def __getitem__(ref self, i: Int) -> ref[self] List[Int]:
        print("hlget", i, len(self.l))
        return self.l

    def __setitem__(mut self, i: Int, var v: List[Int]):
        print("hlset", i)
        self.l = v^


struct GD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> Int:
        print("gdget", d.n)
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        print("gdset", d.n, v)
        self.a = v


struct GDR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, d: D) -> Int:
        print("gdrget", d.n)
        return d.n

    def __setitem__(mut self, d: D, v: Int):
        print("gdrset", d.n, v)
        self.a = v


struct GDM(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut d: D) -> Int:
        d.n += 100
        print("gdmget", d.n)
        return d.n

    def __setitem__(mut self, mut d: D, v: Int):
        print("gdmset", d.n, v)
        self.a = v


struct GDMS(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> Int:
        print("gdmsget", d.n)
        return d.n

    def __setitem__(mut self, mut d: D, v: Int):
        d.n += 1000
        print("gdmsset", d.n, v)
        self.a = v


struct GRet(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> ref[d] D:
        print("gretget", d.n)
        return d

    def __setitem__(mut self, ref d: D, var v: D):
        print("gretset", d.n)
        self.a = v.n


def eat(var h: H) -> Int:
    print("eat", h.d.n)
    return 1


def eatl(var h: HL) -> Int:
    print("eatl", len(h.l))
    return 1


def muth(mut h: H) -> Int:
    h.d = D(9)
    print("muth")
    return 2


def peekh(h: H) -> Int:
    print("peekh", h.d.n)
    return 3


def peekd(d: D) -> Int:
    print("peekd", d.n)
    return d.n


def refd(ref d: D) -> Int:
    print("refd", d.n)
    return d.n


def mutd(mut d: D) -> Int:
    d.n += 5
    print("mutd", d.n)
    return d.n


def grow(mut l: List[Int]) -> Int:
    l.append(4)
    print("grow", len(l))
    return len(l)


def boom(n: Int) raises -> Int:
    print("boom", n)
    if n > 3:
        raise Error("big")
    return n


def three(a: Int, b: Int, c: Int):
    print(a, b, c)


struct Two(Movable):
    var a: Int
    var b: Int

    def __init__(out self, a: Int, b: Int):
        print("Two", a, b)
        self.a = a
        self.b = b

    def m(self, a: Int, b: Int):
        print("Two.m", a, b)



struct GRI(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref i: Int) -> ref[i] Int:
        print("griget", i)
        return i

    def __setitem__(mut self, ref i: Int, v: Int):
        print("griset", i, v)
        self.a = v


struct GRIR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("grirget", i)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.a = v

struct MD(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut ds: List[D]) -> Int:
        ds.append(D(9))
        print("mdget", len(ds))
        return len(ds)

    def __setitem__(mut self, mut ds: List[D], v: Int):
        self.a = v

def main() raises:
    var g = GD()
    var gr = GRet()
    var md = MD()
    var ds = List[D]()
    ds.append(D(3))
    var l = [g[gr[ds[0]]], md[ds]]
    print(len(l))
    print("end")
