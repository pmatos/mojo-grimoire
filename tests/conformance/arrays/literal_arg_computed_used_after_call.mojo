@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct H(Movable):
    var z: Int

    def m(self, a: Array[Int, 1], b: Int):
        print(a[0], b)


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def peek(g: G) -> Int:
    print("peek", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def show2(b: Int, a: Array[Int, 1]):
    print(b, a[0])


def show3(a: Array[Int, 1], c: Array[Int, 1], b: Int):
    print(a[0], c[0], b)


def showp(a: Array[Int, 2], b: Int):
    print(a[0], a[1], b)


def take(var g: G):
    show([g.n + 1], bump_g(g))
    print("in take")


def readp(g: G):
    show([g.n + 1], peek(g))
    print("in readp")


def main():
    var g = G(1)
    show([g.n + 1], bump_g(g))
    print(g.n)
    print("after")
