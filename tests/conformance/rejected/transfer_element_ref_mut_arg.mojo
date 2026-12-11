@fieldwise_init
struct Holder(Movable):
    var n: Int
    var xs: List[Int]


def bump(mut x: Int):
    x += 1


def main():
    var h = Holder(1, [1, 2])
    ref r = h^.xs[0]
    bump(r)
    print(h.xs[0])
