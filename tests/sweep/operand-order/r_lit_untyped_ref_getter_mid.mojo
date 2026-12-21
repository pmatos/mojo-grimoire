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



def main() raises:
    var xs: List[Int] = [1, 2]
    var mm = M()
    var gi = GRI()
    var l = [gi[xs[0]], 5, mm[xs]]
    print(l[0])
    print("end")
