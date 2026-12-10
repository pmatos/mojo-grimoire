@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show(xs: List[Int], k: Int):
    print("show", xs[0], k)
def pick(xs: List[Int], k: Int) -> Int:
    print("pick", xs[0], k)
    return xs[0] % 3


def main():
    var xs: List[Int] = [10, 20, 30]
    var a = T(4)
    var g = G(1)
    print(xs[pick([pz(a), g.n], bump_g(g))])
    print("end")
