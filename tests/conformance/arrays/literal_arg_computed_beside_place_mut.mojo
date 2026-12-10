@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def showp(a: Array[Int, 2], b: Int):
    print(a[0], a[1], b)


def main():
    var g = G(1)
    showp([g.n, g.n + 1], bump_g(g))
    print("after")
