@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def idn(x: Int) -> Int:
    print("idn", x)
    return x


def main():
    var xs: List[Int] = [10, 20, 30]
    var a = T(1)
    print(idn(xs[pz(a)]))
    print("end")
