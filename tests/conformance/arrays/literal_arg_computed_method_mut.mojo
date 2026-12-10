@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct H(Movable):
    var z: Int

    def m(self, a: Array[Int, 1], b: Int):
        print(a[0], b)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def main():
    var g = G(1)
    var h = H(0)
    h.m([g.n + 1], bump_g(g))
    print("after")
