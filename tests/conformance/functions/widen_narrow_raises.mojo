def inc(x: Int) raises -> Int:
    return x + 1

struct Ops(Movable):
    var n: Int
    def __init__(out self, var op: def(Int) thin -> Int) raises:
        var a = 1
        self.n = op(a)

def main() raises:
    var h = inc
    var o = Ops(h)
    print(o.n)
