@fieldwise_init
struct S(Copyable, Movable):
    var x: Int


def f(a: S) -> ref [a] S:
    return S(1)


def main():
    print(1)
