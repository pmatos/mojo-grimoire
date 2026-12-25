# The conversion of `read` to a function that owns its argument destroys that
# argument, so it instantiates the destructor, also where nothing uses the value
# (#1184, D-0014). Only -O0 rejects it.
@fieldwise_init
struct D(Movable):
    var n: Int

    def __deinit__(deinit self):
        var k: Int = [1, 2]
        print(k)


def read(d: D) -> Int:
    return 1


def main():
    var f: def(var D) thin -> Int = read
    print(1)
