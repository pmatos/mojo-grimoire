struct E(ImplicitlyCopyable, Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __iadd__(mut self, o: Int):
        print("eiadd", self.v, o)
        self.v += o

    def __del__(deinit self):
        print("del E", self.v)


struct S(Movable):
    var e: E

    def __init__(out self):
        self.e = E(5)

    def __getitem__(self, i: Int) -> E:
        print("sget", i)
        return self.e

    def __setitem__(mut self, i: Int, v: E):
        print("sset", i, v.v)
        self.e = v


def main():
    var s = S()
    s[0] += 1
    print("after", s.e.v)
