@fieldwise_init
struct V(Copyable):
    var k: Int

    def __radd__(self) -> Int:
        return 2


@fieldwise_init
struct U(Copyable):
    var m: Int

    def __add__(self, o: V) -> Int:
        return 1


def main():
    var u = U(1)
    var v = V(1)
    print(u + v)
    print(zz)
