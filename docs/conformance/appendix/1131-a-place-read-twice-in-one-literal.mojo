@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct W(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("getitem", i)
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show(xs: List[Int], i: Int):
    print(xs[0], xs[1], i)


def main():
    var g = G(1)
    var w = W(5)        # W declares __getitem__ and __setitem__
    show([g.n, w[g.n]], bump_g(g))
    print("after")
