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


def mut_two(a: Int, mut b: Int):
    print(a, b)
    b += 1


def two_ref(ref a: Int, b: Int):
    print(a, b)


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


@fieldwise_init
struct H(Movable):
    var n: Int


def main():
    var k = 1
    var n = 7
    var r = R()
    var z = Z()
    var s = S()
    var xs: List[Int] = [10, 20]
    var h = H(7)
    var ys: List[Int] = [7]
    two_mut(s[z[k]], bump(k))
    print(s.a)
    print("k", k, r.a, xs[0], h.n, ys[0])
