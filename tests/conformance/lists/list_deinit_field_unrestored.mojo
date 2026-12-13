@fieldwise_init
struct H(Movable):
    var xs: List[Int]
    var n: Int


def main():
    var h = H([1], 2)
    h.xs^.__deinit__()
    print(h.n)
