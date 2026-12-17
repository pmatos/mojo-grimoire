@fieldwise_init
struct G(Movable):
    var n: Int


@fieldwise_init
struct W(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def fld(ref g: G) -> ref [g] Int:
    return g.n


def bump(mut g: G) -> Int:
    g.n += 1
    return g.n


def main():
    var g = G(1)
    var w = W(5)        # W declares __getitem__ and __setitem__
    print(w[fld(g)], bump(g))   # fld returns a reference to g.n
