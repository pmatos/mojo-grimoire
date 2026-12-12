@fieldwise_init
struct T(Copyable, Movable):
    var n: Int

    def __del__(deinit self):
        print("del", self.n)


def two(a: T, b: T) -> Int:
    return a.n + b.n


def main():
    var h: def(var T, var T) thin -> Int = two
    print(h(T(1), T(2)))
