@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def peek(g: G) -> Int:
    print("peek", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def main():
    var g = G(1)
    show([g.n + 1], peek(g))
    print("after")
