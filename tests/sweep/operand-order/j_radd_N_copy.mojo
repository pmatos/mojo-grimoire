def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def take(var xs: List[Int]) -> Int:
    print("take")
    return 1


def grow(mut xs: List[Int]) -> Int:
    xs.append(0)
    print("grow")
    return 1


def takes(var t: S) -> Int:
    print("takes")
    return 1


def grows(mut ss: List[S]) -> Int:
    ss.append(S())
    print("grows")
    return 1


struct G(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("gget", i)
        return self.a


def setg(mut g: G) -> Int:
    g.a = 7
    print("setg")
    return 1


def growl(mut ls: List[List[Int]]) -> Int:
    ls.append([0])
    print("growl")
    return 1


struct T(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("tget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("tset", i, v)
        self.a = v


def sett(mut t: T) -> Int:
    t.a = 3
    print("sett")
    return 1


struct U(Movable):
    var a: List[Int]

    def __init__(out self):
        self.a = [10, 20]

    def __getitem__(ref self, i: Int) -> ref[self] List[Int]:
        print("uget", i)
        return self.a

    def __setitem__(mut self, i: Int, var v: List[Int]):
        print("uset", i)
        self.a = v^


def p(x: Int) -> Int:
    print("p", x)
    return x


struct D(Movable):
    var v: Int

    def __init__(out self):
        self.v = 0

    def __del__(deinit self):
        print("del D")


struct T2(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(mut self, i: Int) -> ref[self] Int:
        print("t2get", i)
        return self.a

    def __setitem__(mut self, i: Int, v: String):
        print("t2set", i, v)


struct K(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: String) -> Int:
        print("kget", i)
        return self.a

    def __setitem__(mut self, i: String, v: Int):
        print("kset", i, v)
        self.a = v


def name(mut k: Int) -> String:
    k += 1
    print("name", k)
    return String(k)


struct V(ImplicitlyCopyable, Movable):
    var a: Int

    def __init__(out self):
        self.a = 4

    def __radd__(self, o: Int) -> Int:
        print("radd", o)
        return o + self.a


def idr(ref x: Int) -> ref[x] Int:
    return x


def main():
    var n = 0
    var k = 0
    var v = V()
    n[k] += v
    print(n)
