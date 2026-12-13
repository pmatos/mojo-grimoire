struct S(Movable):
    var xs: List[Int]

    def __init__(out self):
        self.xs = [1, 2, 3]

    def reversed_xs(self) -> List[Int]:
        return self.xs[::-1]


def show(a: List[Int]):
    print(a)


def grow(var a: List[Int]):
    a.append(1)
    print(a)


def every_other(xs: List[Int]) -> List[Int]:
    var a = xs[0:2:1]
    a[0] = 7
    print(a)
    return xs[::2]


def main():
    var xs: List[Int] = [1, 2, 3]
    var b: List[Int] = xs[::1]
    show(xs[::2])
    grow(xs[::1])
    print(b, every_other(xs), xs)
    b = b[1::1]
    b = b[::-1]
    print(b, len(xs[::2]), xs[::1] == xs, xs != xs[::-1])
    var s = S()
    var c = s.xs[::2]
    c[0] = 9
    print(s.xs, c, s.reversed_xs())
    var ys: List[List[Int]] = [[1], [2]]
    var d = ys[::-1]
    d[0][0] = 9
    print(ys, d)
    print(ys[1][::-1])
    ys.append(ys[0][::1])
    print(ys)
    var i = 0
    while xs[i::1]:
        print(xs[i::1])
        i += 1
