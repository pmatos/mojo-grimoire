def inc(x: Int) -> Int:
    return x + 1

@fieldwise_init
struct Ops(Movable):
    var op: def(Int) thin -> Int

def main():
    var h = inc
    var ops = Ops(h)
    print(ops.op(1))
