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


def f(t: T) -> R:
    print("f")
    return R(t.n)


def main():
    var v = f(T(1))
    print("then")
    print(v.n)
