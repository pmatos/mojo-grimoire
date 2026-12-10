@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __neg__(self) -> Nope:
        return 1


def main():
    var s = S(1)
    print(-s)
    print(zz)
