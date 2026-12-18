@fieldwise_init
struct E(ImplicitlyCopyable, Movable):
    var v: Int

    def __add__(self, o: Int) -> E:
        print("eadd", self.v, o)
        return E(self.v + o)


struct S(Movable):
    var e: E

    def __init__(out self):
        self.e = E(5)

    def __getitem__(ref self, i: Int) -> ref [self] E:
        print("sget", i)
        return self.e

    def __setitem__(mut self, i: Int, v: E):
        print("sset", i, v.v)
        self.e = v


def main():
    var s = S()
    s[0] += 1
    print(s.e.v)
