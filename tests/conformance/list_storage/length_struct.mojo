@fieldwise_init
struct S(Movable):
    var xs: List[Int]


def main():
    var xs: List[Int] = [1, 2, 3]
    var z = S(xs^)
    z.xs._len = 2
    print(z.xs, z.xs._len)
