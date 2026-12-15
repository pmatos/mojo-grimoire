struct P(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 1

struct RP(Movable):
    var v: Int
    def __init__(out self):
        self.v = 1
    def __getitem__(self, var g: P) -> Int:
        return g.v
    def __setitem__(mut self, var g: P, v: Int):
        self.v = v

struct GP(Movable):
    var v: Int
    def __init__(out self):
        self.v = 1
    def __getitem__(self, var g: P) -> Int:
        return g.v

def use2(a: Int, b: Int) -> Int:
    return a + b

def take(var p: P) -> Int:
    return p.v

def t():
    var p = P()
    var r = RP()
    var g = GP()
    var x = use2(r[p], p.nope)
    print(p.v)

def main():
    t()
