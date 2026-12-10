@fieldwise_init
struct P(Copyable, Movable):
    var x: Int


def mk() -> P:
    return P(4)


def main():
    f(5, mk())
    print(zz)


def f(P: Int, q: P):
    pass
