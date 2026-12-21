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


def main():
    var m = M()
    var g = G()
    var q = Q()
    var xs: List[Int] = [3]
    var ys: List[Int] = [4, 6]
    var l: List[Int] = [xs[0], m[xs]]
    print(l)
    print(len(xs), len(g.l))
