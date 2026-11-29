@fieldwise_init
struct U(Copyable):
    var m: Int

    def __radd__(self, o: Int) -> Int:
        return 1

    def __neg__(self, x: Int) -> Int:
        return 2


def main():
    var u = U(1)
    print(1 + u)
    print(zz)
