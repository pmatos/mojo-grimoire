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


def done():
    print(1)


def get(d: D) -> def() thin -> None:
    print(d.n)
    return done


def main():
    var g = get(D(1))
    g()
