@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __neg__() -> Int:
        return 1


def main():
    var u = S(1)
    print(-u)
