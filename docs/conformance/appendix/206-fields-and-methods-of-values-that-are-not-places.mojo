@fieldwise_init
struct T(Movable):
    var n: Int


@fieldwise_init
struct H(Movable):
    var t: T


def mkh(n: Int) -> H:
    return H(T(n))


def main():
    var y = mkh(1).t^
