@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get", self.n, i)
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def main():
    var g = G(1)
    print([g.n], g[1])
    var h = G(2)
    show([h.n], bump_g(h))
