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


def mk(v: Int) -> P:
    print("mk", v)
    return P(v)


def main():
    print(rd(rpick(mk(1), P(5), True)))
