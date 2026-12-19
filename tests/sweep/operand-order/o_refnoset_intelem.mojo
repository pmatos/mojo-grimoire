struct U(Copyable, Movable):
    var a: Int
    def __init__(out self):
        self.a = 1
    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        print("set", i, v)
        self.a = v

struct G(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("gget", i)
        return self.a

def p(x: Int) -> Int:
    print("p", x)
    return x

def inc(mut x: Int, y: Int):
    print("inc", x, y)
    x += y

def main():
    var g = G()
    inc(g[p(0)][0], p(3))
    print(g.a)
