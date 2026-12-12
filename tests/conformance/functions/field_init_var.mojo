def inc(x: Int) -> Int:
    return x + 1

struct Ops(Movable):
    var op: def(Int) thin -> Int
    def __init__(out self, var op: def(Int) thin -> Int):
        self.op = op

def main():
    var h = inc
    var ops = Ops(h)
    print(ops.op(1))
