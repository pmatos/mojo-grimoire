@fieldwise_init
struct T(Copyable):
    var n: Int

    def __add__(out r: Int, t: T, k: Int):
        r = t.n + k


def main():
    var u = T(7)
    print(u + 2, T.__add__(u, 3))


def __add__(x: Int, y: Int) -> Int:
    return x + y
