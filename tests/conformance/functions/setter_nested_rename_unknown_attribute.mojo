def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

struct P(Movable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v

struct Q(Movable):
    var v: Int
    def __init__(out self):
        self.v = 1
    def __getitem__(self, g: def(def(Int) thin -> Int) thin -> Int) -> Int:
        return self.v
    def __setitem__(mut self, g: def(def(Int) thin -> Int) thin -> Int, v: Int):
        self.v = v

def main():
    var h = apply
    var q = Q()
    var p = P(1)
    q[h] = p.nope
