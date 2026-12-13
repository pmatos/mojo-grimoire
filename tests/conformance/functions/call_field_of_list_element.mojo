def inc(x: Int) -> Int:
    return x + 1


def dec(x: Int) -> Int:
    return x - 1


@fieldwise_init
struct Ops(Movable):
    var op: def(Int) thin -> Int


def main():
    var xs: List[Ops] = [Ops(dec)]
    print(xs[0].op(4))
