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


def take(var d: D):
    print(d.n)


def main():
    var g: def(var D) thin -> None = take
    g = view
    g(D(1))
