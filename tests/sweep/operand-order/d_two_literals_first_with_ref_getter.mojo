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


def g(xs: List[Int], ys: List[Int]):
    print("g", xs, ys)


def main():
    var a = C(1)
    var q = Q(2)
    g([a.n, q[0]], [7])
