# As `value_unused_conversion_instantiated`, for an argument of a function that
# does not use its parameter (#1184, D-0014). Only -O0 rejects it.
@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        var k: Int = [1, 2]
        print(k)


def read(d: D) -> Int:
    return 1


def take(f: def(var D) thin -> Int):
    pass


def main():
    take(read)
    print(1)
