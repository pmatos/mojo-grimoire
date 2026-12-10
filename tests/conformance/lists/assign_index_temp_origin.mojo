@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: T) -> ref [x] T:
    return x


def vv(ref x: T) -> Int:
    print("vv", x.v)
    return x.v


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var xs: List[T] = [T(10), T(11), T(12)]
    xs[vv(same(mk(0)))] = mk(7)
    print("end")
