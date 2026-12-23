@fieldwise_init
struct W(Movable):
    var v: Int

    def __getitem__(self, i: Int) -> Int:
        return self.v + i

    def __setitem__(mut self, i: Int, x: Int):
        self.v = x

@fieldwise_init
struct G(Movable):
    var n: Int

def fld(ref a: G) -> ref[a] Int:
    return a.n

def bump(mut g: G) -> Int:
    g.n += 1
    return g.n

def main():
    var g = G(1)
    var w = W(5)
    print(w[fld(g)], bump(g))
