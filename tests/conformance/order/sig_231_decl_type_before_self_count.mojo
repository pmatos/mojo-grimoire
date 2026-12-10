@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__(a: Nope) -> Int:
        return 200


def main():
    print(1)
