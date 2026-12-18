struct G(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("gget", i)
        return self.a


struct T(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("tget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("tset", i, v)
        self.a = v


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


def main():
    var k = 0
    var g = G()
    g[bump(k)] += bump(k)
    print(g.a, k)
    var t = T()
    t[bump(k)] += bump(k)
    print(t.a, k)
    t[t[k]] += t[k]
    print(t.a, k)
