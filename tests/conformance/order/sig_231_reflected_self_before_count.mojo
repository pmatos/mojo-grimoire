@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__() -> Int:
        return 200


def main():
    var u = S(1)
    print(1 + u)
