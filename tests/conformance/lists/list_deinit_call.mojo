@fieldwise_init
struct S(Copyable):
    var x: Int

    def __deinit__(deinit self):
        print(self.x)


@fieldwise_init
struct H(Movable):
    var xs: List[Int]
    var n: Int


def owned(var xs: List[Int]):
    print(len(xs))
    xs^.__deinit__()


def reset(mut xs: List[Int]):
    xs^.__deinit__()
    xs = [7]


def main():
    var xs: List[S] = [S(1), S(2)]
    print(10)
    xs^.__deinit__()
    print(11)
    xs = [S(3)]
    print(len(xs))
    var k = 0
    while k < 2:
        xs^.__deinit__()
        xs = [S(k + 4)]
        k += 1
    if k == 2:
        xs^.__deinit__()
    print(12)
    var xss: List[List[S]] = [[S(6)], [S(7)]]
    xss^.__deinit__()
    print(13)
    var h = H([1], 2)
    h.xs^.__deinit__()
    h.xs = [3]
    print(h.xs, h.n)
    var ns: List[Int] = [8]
    owned(ns^)
    var ms: List[Int] = [9]
    reset(ms)
    print(ms)
