@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def sum1(a: Array[Int, 1], b: Int) -> Int:
    return a[0] + b


def main():
    var g = G(1)
    show([g.n + 1], sum1([g.n], bump_g(g)))
    print("after")
