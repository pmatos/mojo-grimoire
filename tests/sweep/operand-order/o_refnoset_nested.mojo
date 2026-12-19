struct G(Movable):
    var a: Int
    var xs: List[Int]
    def __init__(out self):
        self.a = 1
        self.xs = [1, 2]
    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("gget", i)
        return self.a

struct M(Movable):
    var a: Int
    def __init__(out self):
        self.a = 1
    def __getitem__(mut self, i: Int) -> ref[self] Int:
        print("mget", i)
        return self.a

struct L(Movable):
    var xs: List[Int]
    def __init__(out self):
        self.xs = [1, 2]
    def __getitem__(ref self, i: Int) -> ref[self] List[Int]:
        print("lget", i)
        return self.xs

@fieldwise_init
struct E(Copyable, Movable):
    var n: Int

struct H(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("hget", i)
        return self.e

struct D(Movable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def __deinit__(deinit self):
        print("del D", self.v)

def p(x: Int) -> Int:
    print("p", x)
    return x

def main():
    var l = L()
    l[p(0)][p(1)] = p(7)
    print(l.xs[1])
