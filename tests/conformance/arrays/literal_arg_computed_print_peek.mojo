@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def peek(g: G) -> Int:
    print("peek", g.n)
    return g.n


def main():
    var g = G(1)
    print([g.n + 1], peek(g))
    print("after")
