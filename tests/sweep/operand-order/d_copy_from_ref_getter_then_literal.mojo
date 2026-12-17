struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct Q(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("getQ")
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        pass

    def __deinit__(deinit self):
        print("del Q")


struct Z(Movable):
    var c: C

    def __init__(out self, n: Int):
        self.c = C(n)

    def __getitem__(ref self, i: Int) -> ref [self] C:
        print("getZ")
        return self.c

    def __setitem__(mut self, i: Int, v: C):
        pass

    def __deinit__(deinit self):
        print("del Z")


def f(var a: C, xs: List[Int]):
    print("f", a.n, xs)


def main():
    var z = Z(1)
    var q = Q(2)
    f(z[0], [7, q[0]])
