@fieldwise_init
struct P(Copyable, Movable):
    var a: Int


def change(mut xs: List[P]) -> Int:
    xs.append(P(3))
    return 3


def same(ref p: P) -> ref[p] P:
    return p


def main():
    var xs: List[P] = [P(1), P(2)]
    print(change(xs), same(xs[0]).a)
    while same(xs[0]).a == 1:
        _ = change(xs)
        xs[0].a = 2
    print(xs[0].a)
