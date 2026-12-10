@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct S2(Movable):
    var a: Array[Int, 1]
    var b: Int


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def main():
    var g = G(1)
    var s = S2([g.n + 1], bump_g(g))
    print(s.a[0], s.b)
    print("after")
