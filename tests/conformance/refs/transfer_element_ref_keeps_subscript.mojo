def touch(ref x: List[Int]):
    print(len(x))


def pick(ref x: List[Int]) -> ref [x] List[Int]:
    return x


@fieldwise_init
struct Holder(Movable):
    var ll: List[List[Int]]
    var n: Int


def main():
    var h = Holder([[1, 2]], 3)
    ref r = h^.ll[0]
    ref e = r[0]
    touch(r)
    _ = pick(r)
    print(e)
