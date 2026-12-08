@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get", self.n, i)
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

    def __deinit__(deinit self):
        print("del", self.n)


def bump_g(mut g: G) -> Int:
    print("mark", g.n)
    return g.n


def main():
    var g = G(1)
    var u = print([g.n], bump_g(g))
    print("after")
