@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__(self, a: Int, b: Nope) -> Int:
        return 1


def main():
    print(1)
