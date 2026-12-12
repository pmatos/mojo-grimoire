@fieldwise_init
struct Q(Movable):
    var n: Int


@fieldwise_init
struct P(Equatable, Movable):
    var q: Q


def main():
    var a = P(Q(1))
    var b = P(Q(2))
    print(a == b, a != b, a == a, b != b)
