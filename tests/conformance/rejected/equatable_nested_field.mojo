@fieldwise_init
struct Q(Movable):
    var n: Int


@fieldwise_init
struct P(Equatable, Movable):
    var q: Q


@fieldwise_init
struct Outer(Equatable, Movable):
    var inner: P


def main():
    var a = Outer(P(Q(2)))
    print(a == a)
