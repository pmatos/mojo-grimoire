@fieldwise_init
struct P(ImplicitlyCopyable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


struct S2(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, i: Int) -> P:
        print("get", i)
        return P(i + 7)

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i)


def rpick3(a: P, b: P, c: P, first: Bool) -> ref [a, b, c] P:
    if first:
        return a
    return c


def rd(x: P) -> Int:
    print("rd", x.v)
    return x.v


def main():
    var s = S2()
    print(rd(rpick3(s[1], P(5), s[2], True)))
