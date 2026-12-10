@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def same(ref x: T) -> ref [x] T:
    return x


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var ts: List[T] = [T(0), T(1), T(2)]
    ref e = ts[pz(same(mk(2)))]
    print(e.v)
    print("end")
