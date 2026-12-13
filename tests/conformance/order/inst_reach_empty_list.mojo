def bad() -> Int:
    var k: Int = [1, 2]
    return k


@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        print(bad())


def main():
    _ = List[D]()
