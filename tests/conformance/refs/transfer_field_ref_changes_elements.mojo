@fieldwise_init
struct Holder(Movable):
    var n: Int
    var xs: List[Int]


def main():
    var h = Holder(1, [1, 2])
    ref s = h^.xs
    s[0] = 7
    ref r = s[1]
    r = 8
    s.append(3)
    print(h.xs[0], h.xs[1], len(h.xs))
