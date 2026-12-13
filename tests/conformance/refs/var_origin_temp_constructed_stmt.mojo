@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def f(var a: D) -> ref [a] D:
    print("in f", a.n)
    return a


def main():
    f(D(3))
    print("after")
