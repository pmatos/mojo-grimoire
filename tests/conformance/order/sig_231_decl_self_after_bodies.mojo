@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__() -> Int:
        return 200


def main():
    print(zz)
