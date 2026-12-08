@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get", self.n, i)
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

    def bump(mut self) -> Int:
        self.n += 1
        print("bump", self.n)
        return self.n


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def main():
    var g = G(1)
    print([g.n], bump_g(g))
    var h = G(3)
    print([h.n], h.bump())
