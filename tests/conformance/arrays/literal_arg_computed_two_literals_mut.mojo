@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show3(a: Array[Int, 1], c: Array[Int, 1], b: Int):
    print(a[0], c[0], b)


def main():
    var g = G(1)
    show3([g.n + 1], [g.n + 2], bump_g(g))
    print("after")
