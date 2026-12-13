@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def f(var a: D) -> ref [a] D:
    print("in f", a.n)
    return a


def main():
    ref r = f(D(4))
    print("after")
