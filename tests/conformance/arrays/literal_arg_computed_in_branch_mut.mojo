@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)

    def get(self) -> Int:
        print("get", self.n)
        return self.n

    def showm(self, a: Array[Int, 1], b: Int):
        print("showm", self.n, a[0], b)


@fieldwise_init
struct W(Movable):
    var v: Int

    def __getitem__(self, i: Int) -> Int:
        print("getitem", i)
        return self.v

    def __setitem__(mut self, i: Int, x: Int):
        self.v = x


@fieldwise_init
struct S2(Movable):
    var a: Array[Int, 1]
    var b: Int


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def peek(g: G) -> Int:
    print("peek", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def shown(a: Array[Array[Int, 1], 2], b: Int):
    print(a[0][0], a[1][0], b)


def take2(a: Array[Int, 1], var g: G):
    print("take2", a[0], g.n)


def sum1(a: Array[Int, 1], b: Int) -> Int:
    return a[0] + b


def ret(var g: G) -> Int:
    return sum1([g.n + 1], bump_g(g))


def show2(b: Int, a: Array[Int, 1]):
    print(b, a[0])


def sg(a: Array[G, 1], b: Int):
    print("sg", a[0].n, b)


def slg(a: List[G], b: Int):
    print("slg", a[0].n, b)


def mf(mut g: G):
    show([g.n + 1], bump_g(g))
    print("in mf")


def eat(var h: G) -> Int:
    return h.n


def mk(g: G) -> G:
    print("mk", g.n)
    return G(g.n + 10)


def main():
    var g = G(1)
    if g.n > 0:
        show([g.n + 1], bump_g(g))
    print("x")
    print("after")
