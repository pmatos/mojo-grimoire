@fieldwise_init
struct Point(Copyable, Movable):
    var n: Int


@fieldwise_init
struct Holder(Movable):
    var ps: List[Point]


def main():
    var h = Holder([Point(2)])
    ref r = h^.ps[0]
    r.n = 7
    print(h.ps[0].n)
