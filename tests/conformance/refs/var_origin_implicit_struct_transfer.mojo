@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var x: Int


def f(var a: T) -> ref [a] T:
    return a


def main():
    var t = T(1)
    ref r = f(t^)
    t = T(4)
    print(r.x)
