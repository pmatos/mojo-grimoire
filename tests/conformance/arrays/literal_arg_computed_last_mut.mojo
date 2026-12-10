@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show2(b: Int, a: Array[Int, 1]):
    print(b, a[0])


def main():
    var g = G(1)
    show2(bump_g(g), [g.n + 1])
    print("after")
