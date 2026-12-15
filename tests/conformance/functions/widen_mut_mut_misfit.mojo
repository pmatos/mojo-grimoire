def inc(x: Int) -> Int:
    return x + 1

struct Ops(Movable):
    var n: Int
    def __init__(out self, mut op: def(mut Int) thin -> Int, x: Int) raises:
        var a = 1
        self.n = op(a)

def main() raises:
    var h = inc
    var o = Ops(h, True)
    print(o.n)
