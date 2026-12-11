@fieldwise_init
struct S(ImplicitlyCopyable, Movable):
    var x: Int


def f(var a: S) -> ref [a] S:
    return a


def main():
    var s = S(1)
    var y = f(s^)
    print(y.x)
