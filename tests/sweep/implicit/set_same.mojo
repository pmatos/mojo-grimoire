struct C(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("ccopy", copy.n)
        self.n = copy.n

    def __deinit__(deinit self):
        print("cdel", self.n)


struct K:
    var c: C

    def __init__(out self):
        self.c = C(0)

    def __getitem__(self, i: C) -> C:
        print("get", i.n)
        return self.c

    def __setitem__(mut self, i: C, v: C):
        print("set", i.n, v.n)
        self.c = v


def e(n: Int) -> Int:
    print("e", n)
    return n


def main():
    var k = K()
    print("a")
    k[3] = 4
    print("b")
    k[e(5)] = e(6)
    print("c")
    k[C(7)] = 8
    print("end")
