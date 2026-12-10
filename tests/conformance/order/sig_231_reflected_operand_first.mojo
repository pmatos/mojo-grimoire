@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__(self, a: Int) -> ref [a] Int:
        return a


def main():
    var u = S(1)
    print(zz + u)
