@fieldwise_init
struct S(Copyable, Movable):
    var x: Int


def mk() -> S:
    return S(1)


def f(a: S) -> ref [a] S:
    return mk()


def main():
    print(1)
