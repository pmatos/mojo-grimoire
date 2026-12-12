@fieldwise_init
struct Q(Movable):
    var n: Int


@fieldwise_init
struct P(Equatable, Movable):
    var q: Q


def bad(a: P, b: P) -> Bool:
    return a == b


def main():
    print(1)
