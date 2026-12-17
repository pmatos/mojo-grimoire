@fieldwise_init
struct S(Movable):
    var n: Int


def f(mut a: S) -> ref [a] S:   # S is Movable
    return a

def main():
    var s = S(1)
    f(s)
