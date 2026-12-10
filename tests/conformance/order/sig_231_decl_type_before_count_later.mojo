@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__(self, a: Nope, b: Int) -> Int:
        return 1


def main():
    print(1)
