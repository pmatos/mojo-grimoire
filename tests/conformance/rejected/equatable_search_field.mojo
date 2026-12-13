@fieldwise_init
struct Q(Movable):
    var n: Int


@fieldwise_init
struct P(Equatable, Movable):
    var q: Q


def main():
    var a: List[P] = [P(Q(1))]
    print(a.count(P(Q(2))))
