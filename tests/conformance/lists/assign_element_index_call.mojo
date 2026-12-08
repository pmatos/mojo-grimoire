@fieldwise_init
struct T(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def idx(i: Int) -> Int:
    print("idx", i)
    return i


def main():
    var hs: List[T] = [T(7), T(8)]
    hs[idx(1)] = mk(1)
    print(hs[1].n)
