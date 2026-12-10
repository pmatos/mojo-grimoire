@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def sum1(a: Array[Int, 1], b: Int) -> Int:
    return a[0] + b


def ret(var g: G) -> Int:
    return sum1([g.n + 1], bump_g(g))


def main():
    var g = G(1)
    print(ret(g^))
    print("after")
