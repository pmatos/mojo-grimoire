def bad() -> Int:
    var k: Int = [1, 2]
    return k


@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        print(bad())


def view(d: D):
    print(d.n)


def main():
    if False:
        var g = view
        g(D(1))
    print(1)
