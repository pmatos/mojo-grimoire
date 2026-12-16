@fieldwise_init
struct M(Movable):
    var i: Int


def main():
    var xs: List[M] = [M(1)]
    xs^._unsafe_assume_destroyed_and_deallocate()
