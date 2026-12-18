@fieldwise_init
struct E(ImplicitlyCopyable, Movable):
    var v: Int

    def __iadd__(mut self, o: Int):
        print("eiadd", self.v, o)
        self.v += o


struct S(Movable):
    var e: E

    def __init__(out self):
        self.e = E(5)

    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("sget", i)
        return self.e

    def __setitem__(mut self, i: Int, v: E):
        print("sset", i, v.v)
        self.e = v


def p(x: Int) -> Int:
    print("p", x)
    return x


def main():
    var s = S()
    s[p(0)] += p(2)
    print(s.e.v)
