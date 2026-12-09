@fieldwise_init
struct T(ImplicitlyCopyable, Movable):
    var n: Int


def take(var t: T) -> T:
    return t


def main():
    var t = T(1)
    var q = [[t], [take(t^)]]
    print(q[0][0].n, q[1][0].n)
