@fieldwise_init
struct U(Copyable):
    var m: Int

    def __add__(self) -> Int:
        return 1


@fieldwise_init
struct V(Copyable):
    var k: Int

    def __radd__(self, o: U) -> Int:
        return 2


def main():
    var u = U(1)
    var v = V(1)
    print(u + v)
    print(zz)
