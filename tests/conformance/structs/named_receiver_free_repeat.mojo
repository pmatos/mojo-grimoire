@fieldwise_init
struct T(Copyable):
    var n: Int

    def __add__(t: T, k: Int) -> Int:
        return t.n + k

    def __add__(q: Int, k: Int) -> Int:
        return k


def main():
    var u = T(7)
    print(u + 2, T.__add__(u, 3))


def __add__(x: Int, y: Int) -> Int:
    return x + y
