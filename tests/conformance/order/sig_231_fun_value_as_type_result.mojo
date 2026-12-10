@fieldwise_init
struct P(Copyable, Movable):
    var x: Int


def mk() -> P:
    return P(4)


def main():
    print(f(5, 2))


def f(P: Int, q: Int) -> P:
    return mk()
