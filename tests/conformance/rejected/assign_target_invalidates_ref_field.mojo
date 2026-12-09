@fieldwise_init
struct S(Movable):
    var xs: Array[List[Int], 1]


def main():
    var s = S([[1]])
    ref r = s.xs[0][0]
    s.xs[0][0] = r
    print(s.xs[0])
