@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def main():
    var g = G(1)
    var h = G(5)
    print([g.n + 1], h.n, bump_g(g))
    print("after")
