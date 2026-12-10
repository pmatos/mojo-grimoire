def main():
    f(1, S(1, 2))
    var x: Int = True


def f(a: Int, s: S, q: Nope):
    pass


@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
    var x: Int
