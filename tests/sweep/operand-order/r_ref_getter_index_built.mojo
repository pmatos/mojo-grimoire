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


def main():
    var g = G()
    var h = H(3)
    two(g[h[0]], g[h[1]])
    print("end")
