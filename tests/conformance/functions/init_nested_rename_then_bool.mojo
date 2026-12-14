def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def apply2(f: def(Int) thin -> Int) -> Int:
    return f(2)

struct Ops(Movable):
    var v: Int
    def __init__(out self, var op: def(def(Int) thin -> Int) thin -> Int, x: Int):
        self.v = op(inc) + x

def main():
    var h = apply
    var o = Ops(h, True)
    print(o.v)
