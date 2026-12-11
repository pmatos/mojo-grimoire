@fieldwise_init
struct Holder(Movable):
    var n: Int
    var vs: List[Array[List[Int], 1]]


def main():
    var h = Holder(1, [[[1, 2]]])
    ref r = h^.vs[0]
    print(r[0][0], r[0])
    var ws: List[Array[List[Int], 1]] = [[[3]]]
    ref q = ws^.__getitem__(0)
    print(q[0][0], q[0])
