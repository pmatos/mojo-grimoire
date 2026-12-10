@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __call__(self, a: Int, a: Int) -> Int:
        return 1


def main():
    var s = S(1)
    print(s(zz, 1))
