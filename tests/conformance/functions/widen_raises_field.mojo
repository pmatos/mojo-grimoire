def inc(x: Int) -> Int:
    return x + 1

@fieldwise_init
struct Ops(Movable):
    var op: def(Int) thin raises -> Int

def main() raises:
    var h = inc
    var o = Ops(h)
    print(1)
