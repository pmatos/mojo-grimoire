def g(u: U):
    print(1 + u)


def main():
    print(zz)


@fieldwise_init
struct U(Copyable):
    var m: Int

    def __radd__(self) -> Int:
        return 200
