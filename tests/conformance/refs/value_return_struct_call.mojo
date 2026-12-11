@fieldwise_init
struct S(Copyable, Movable):
    var x: Int


def g() -> S:
    return S(1)


def f(a: S) -> ref [a] S:
    return g()


def main():
    print(1)
