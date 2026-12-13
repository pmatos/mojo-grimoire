def __iadd__(x: Int, y: Int):
    print(x + y)


@fieldwise_init
struct T(Copyable):
    var n: Int

    def __iadd__(mut t: T, k: Int):
        t.n += k


def main():
    var u = T(7)
    u += 2
    print(u.n)
    __iadd__(4, 3)
