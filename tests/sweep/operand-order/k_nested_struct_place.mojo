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
struct G(Movable):
    var n: Int
    def __init__(out self):
        self.n = 0
    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("G", i)
        return self.n
def gn(mut g: G, v: Int) -> Int:
    g.n = v
    return 5
def st(mut i: Int, v: Int) -> Int:
    i = v
    return 5
def main():
    var s = S()
    var g = G()
    s[g[0]][0] += gn(g, 1)
    print(s.a)
    var j = 0
    var i = 0
    s[j[i]][0] += st(j, 1)
    print(s.a)
