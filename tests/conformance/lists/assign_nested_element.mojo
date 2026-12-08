@fieldwise_init
struct T(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var mm: List[List[T]] = [[T(1), T(2)], [T(3)]]
    mm[0][0] = mk(4)
    print("mid")
    var arr: Array[T, 2] = [T(5), T(6)]
    arr[1] = mk(7)
    print(mm[0][0].n, arr[1].n)
