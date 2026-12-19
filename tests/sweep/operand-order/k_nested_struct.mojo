struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 7

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


struct W(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0


def num(ref w: W) -> ref[w] Int:
    print("num")
    return w.n


def st(mut i: Int, v: Int) -> Int:
    i = v
    print("st", v)
    return 5


def main():
    var s = S()
    var xs: List[Int] = [0, 1, 0]
    var i = 0
    s[xs[i]][0] += st(xs[0], 1)
    print(s.a)
    xs[0] = 0
    s[xs[i]][0] = st(xs[0], 1)
    print(s.a)
    var w = W()
    s[num(w)][0] += st(w.n, 1)
    print(s.a)
    var j = 0
    s[j][0] += st(j, 1)
    print(s.a)
