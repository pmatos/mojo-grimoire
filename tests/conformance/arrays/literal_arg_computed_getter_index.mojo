@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct W(Movable):
    var v: Int

    def __getitem__(self, i: Int) -> Int:
        print("getitem", i)
        return self.v

    def __setitem__(mut self, i: Int, x: Int):
        self.v = x


def peek(g: G) -> Int:
    print("peek", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def main():
    var g = G(1)
    var w = W(5)
    show([g.n + 1], w[peek(g)])
    print("after")
