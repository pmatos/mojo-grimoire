@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __bool__(self, x: Int) -> Bool:
        return True


def main():
    var u = S(1)
    ref r = u and u
    print(zz)
