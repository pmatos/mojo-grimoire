@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__(self, a: Int, b: Nope) -> Int:
        return 1


def main():
    var u = S(1)
    print(1 + u)
