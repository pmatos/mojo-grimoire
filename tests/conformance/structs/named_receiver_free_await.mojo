def __await__(x: Int):
    print(x)


@fieldwise_init
struct T(Copyable):
    var n: Int

    def __await__(out r: Int, t: T):
        r = t.n


def main():
    var u = T(7)
    print(T.__await__(u))
    __await__(4)
