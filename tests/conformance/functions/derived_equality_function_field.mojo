def inc(x: Int) -> Int:
    return x + 1


def twice(x: Int) -> Int:
    return x * 2


@fieldwise_init
struct Op(Copyable, Equatable, Movable):
    var f: def(Int) thin -> Int


def main():
    var a = Op(inc)
    var b = Op(twice)
    print(a == b, a != b)
