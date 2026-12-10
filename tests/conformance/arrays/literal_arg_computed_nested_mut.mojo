@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def peek(g: G) -> Int:
    print("peek", g.n)
    return g.n


def shown(a: Array[Array[Int, 1], 2], b: Int):
    print(a[0][0], a[1][0], b)


def main():
    var g = G(1)
    shown([[g.n + 1], [peek(g)]], bump_g(g))
    print("after")
