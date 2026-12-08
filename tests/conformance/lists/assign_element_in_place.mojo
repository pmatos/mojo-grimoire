@fieldwise_init
struct T(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var hs: List[T] = [T(7), T(8)]
    hs[0] = mk(9)
    var x = T(4)
    x = mk(5)
    print(hs[0].n, x.n)
