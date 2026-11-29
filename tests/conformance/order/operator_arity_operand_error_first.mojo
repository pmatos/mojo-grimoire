@fieldwise_init
struct U(Copyable):
    var m: Int

    def __radd__(self) -> Int:
        return 200


def f(x: Int) -> Int:
    return x


def main():
    var u = U(1)
    print(f(zz) + u)
