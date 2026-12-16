@fieldwise_init
struct M(Movable):
    var i: Int


def main():
    var xs: List[M] = [M(1)]
    xs._grow_amortized(4)
    print(xs[0].i)
