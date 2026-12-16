@fieldwise_init
struct M(Movable):
    var i: Int


def main():
    var xs: List[M] = [M(1)]
    xs._unchecked_grow(3, M(2))
