def bad() -> Int:
    var k: Int = [1, 2]
    return k


struct D(Movable):
    var n: Int

    def __init__(out self, x: Int):
        self.n = x
        print(x[2])

    def __deinit__(deinit self):
        print(bad())


def main():
    _ = D(1)
