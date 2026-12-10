@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


@fieldwise_init
struct P(ImplicitlyCopyable):
    var v: Int

    def __deinit__(deinit self):
        print("pdrop", self.v)


struct S2(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, i: Int) -> P:
        print("get", i)
        return P(i + 7)

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i)


def rpick(a: P, b: P, first: Bool) -> ref [a, b] P:
    if first:
        return a
    return b


def rsame(x: P) -> ref [x] P:
    return x


def rd(x: P) -> Int:
    print("rd", x.v)
    return x.v % 3


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def main():
    var s = S2()
    var xs: List[Int] = [10, 20, 30]
    xs[rd(rpick(P(4), s[2], False))] = 7
    print(xs[0], xs[1], xs[2])
    print("end")
