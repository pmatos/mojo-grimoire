def inc(x: Int) -> Int:
    return x + 1

struct Ops(Movable):
    var n: Int
    def __init__(out self, var op: def(Int) thin raises -> Int) raises:
        var a = 1
        self.n = op(a)

def main() raises:
    var h = inc
    var o = Ops(inc)
    print(o.n)
