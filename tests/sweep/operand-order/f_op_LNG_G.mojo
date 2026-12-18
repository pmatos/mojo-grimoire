struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("get", k)
        return k * 10

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("zget", k)
        return 0

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def show(a: Int, b: Int):
    print(a, b)


def two_mut(mut a: Int, b: Int):
    print(a, b)
    a += 1


def two_ref(ref a: Int, b: Int):
    print(a, b)


@fieldwise_init
struct H(Movable):
    var n: Int


def grow(mut xs: List[Int]) -> Int:
    xs.append(0)
    xs.append(0)
    xs.append(0)
    print("grow", len(xs))
    return 5


def show3(a: Int, b: Int, c: Int):
    print(a, b, c)


struct D(Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def __del__(deinit self):
        print("del", self.a)


def mkd() -> D:
    print("mkd")
    return D(0)


def idx(d: D) -> Int:
    print("idx")
    return 0


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return 0

    def __setitem__(mut self, i: Int, v: Int):
        self.a = v


def showl(xs: List[Int]):
    print(xs[0], xs[1])


def idt(var d: D) -> Int:
    print("idt")
    return 0


def idr(ref x: Int) -> ref[x] Int:
    return x


def main():
    var k = 1
    var n = 7
    var r = R()
    var s = S()
    var z = Z()
    print("start")
    print([n[z[k]]] + r[k])
    print("k", k, s.a)
