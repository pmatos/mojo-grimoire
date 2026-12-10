@fieldwise_init
struct P(Copyable, Movable):
    var x: Int


def mk() -> P:
    return P(4)


def main():
    f(zz, mk())


def f(P: Int, q: P):
    pass
