@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __add__(self, o: Nope) -> Int:
        return 1


def main():
    var u = S(1)
    var v = S(2)
    print(u + v)
    print(zz)
