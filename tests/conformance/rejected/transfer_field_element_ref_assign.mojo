@fieldwise_init
struct Holder(Movable):
    var n: Int
    var xs: List[Int]


def main():
    var h = Holder(1, [1, 2])
    ref r = h^.xs[0]
    r = 7
    print(h.xs[0])
