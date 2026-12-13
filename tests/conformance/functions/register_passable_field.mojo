def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct Ops(TrivialRegisterPassable):
    var op: def(Int) thin -> Int


def main():
    var ops = Ops(inc)
    print(ops.op(1))
