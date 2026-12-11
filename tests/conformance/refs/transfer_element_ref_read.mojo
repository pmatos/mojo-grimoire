@fieldwise_init
struct Holder(Movable):
    var n: Int
    var xs: List[Int]


def main():
    var h = Holder(1, [1, 2])
    ref r = h^.xs[1]
    print(r)
    var ys: List[Int] = [3, 4]
    ref q = ys^.__getitem__(0)
    print(q + r)
