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

    def m(self, t: T) -> R:
        print("m")
        return R(t.n + 1)


def main():
    var r = R(5)
    var v = r.m(T(1))
    print("end")
