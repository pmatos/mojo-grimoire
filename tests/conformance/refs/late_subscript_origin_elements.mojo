@fieldwise_init
struct P(ImplicitlyCopyable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def rpick(a: P, b: P, first: Bool) -> ref [a, b] P:
    if first:
        return a
    return b


def rd(x: P) -> Int:
    print("rd", x.v)
    return x.v


def main():
    var xs: List[P] = [P(3)]
    print(rd(rpick(xs[0], P(5), True)))
    var ys: Array[P, 1] = [P(4)]
    print(rd(rpick(ys[0], P(6), True)))
