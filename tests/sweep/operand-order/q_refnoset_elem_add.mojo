@fieldwise_init
struct E(Copyable, Movable):
    var n: Int
    var xs: List[Int]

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

struct H(Movable):
    var e: E
    var s: S
    def __init__(out self):
        self.e = E(1, [1, 2])
        self.s = S()
    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("hget", i)
        return self.e

struct HS(Movable):
    var s: S
    def __init__(out self):
        self.s = S()
    def __getitem__(ref self, i: Int) -> ref[self] S:
        print("hsget", i)
        return self.s

def p(x: Int) -> Int:
    print("p", x)
    return x

def main():
    var h = H()
    var g = HS()
    h[p(0)].xs[p(1)] += p(2)
    print(h.e.xs[1])
