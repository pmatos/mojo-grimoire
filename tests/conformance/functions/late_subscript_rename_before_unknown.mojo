def apply(f: def(x: Int) thin -> Int) -> Int:
    return 1

def add(a: Int, b: Int) -> Int:
    return a + b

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
    print(add(q[h], zz))
    print(q.v)
