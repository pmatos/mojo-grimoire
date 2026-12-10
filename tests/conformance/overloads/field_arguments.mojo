@fieldwise_init
struct P(Copyable, Movable):
    var a: Int
    var b: Bool


def f(k: Int) -> Int:
    return 1


def f(k: Bool) -> Int:
    return 2


def main():
    var p = P(3, True)
    print(f(p.a), f(p.b))
