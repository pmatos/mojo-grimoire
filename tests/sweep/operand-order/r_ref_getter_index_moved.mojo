struct D(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct H(Movable):
    var d: D

    def __init__(out self, n: Int):
        self.d = D(n)

    def __getitem__(ref self, i: Int) -> ref[self] D:
        print("hget", i)
        return self.d

    def __setitem__(mut self, i: Int, var v: D):
        self.d = v^


struct G(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref d: D) -> Int:
        print("gget", d.n)
        return d.n

    def __setitem__(mut self, ref d: D, v: Int):
        self.a = v


def two(a: Int, b: Int):
    print(a, b)


def eat(var h: H) -> Int:
    print("eat", h.d.n)
    return 1


def muth(mut h: H) -> Int:
    h.d = D(9)
    print("muth")
    return 2


def peekh(h: H) -> Int:
    print("peekh", h.d.n)
    return 3


def main():
    var g = G()
    var h = H(3)
    two(g[h[0]], eat(h^))
    print("end")
