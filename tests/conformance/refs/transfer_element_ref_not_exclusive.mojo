def rf(ref a: Int, ref b: List[Int]):
    print(a, len(b))


@fieldwise_init
struct Holder(Movable):
    var ll: List[List[Int]]
    var n: Int


def main():
    var h = Holder([[1, 2]], 3)
    ref r = h^.ll[0]
    rf(r[0], r)
