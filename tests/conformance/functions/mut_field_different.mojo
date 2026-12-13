def inc(x: Int) -> Int:
    return x + 1


def dec(y: Int) -> Int:
    return y - 1


@fieldwise_init
struct Ops(Movable):
    var op: def(x: Int) thin -> Int


def replace(mut f: def(y: Int) thin -> Int):
    print(f(2))
    f = dec


def main():
    var ops = Ops(inc)
    replace(ops.op)
    print(ops.op(2))
