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


def rpick(a: P, b: P, first: Bool) -> ref [a, b] P:
    if first:
        return a
    return b


def rd(x: P) -> Int:
    print("rd", x.v)
    return x.v


def main():
    var s = S2()
    print(rd(rpick(P(5), s[1], False)))
    print(rd(rpick(P(6), s[1], True)))
