@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __add__(self, a: Nope) -> Int:
        return 1


def main():
    var u = S(1)
    print(u + 1)
    print(zz)
