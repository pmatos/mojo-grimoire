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


def tell(n: Int) -> Int:
    print("tell", n)
    return n


def main():
    var s = S2()
    print(rd(rpick(s[tell(1)], P(tell(5)), True)))
    print(rd(rpick(s[tell(2)], s[tell(3)], True)))
