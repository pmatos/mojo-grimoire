@fieldwise_init
struct T:
    var n: Int

    def __deinit__(deinit self):
        print("del T", self.n)


@fieldwise_init
struct R(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del R", self.n)


def two(a: T, b: T) -> R:
    print("two")
    return R(a.n)


def main():
    var v = two(T(1), T(2))
    print("end")
