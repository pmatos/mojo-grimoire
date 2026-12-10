@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __bool__(self) -> Nope:
        return True


def main():
    var u = S(1)
    var x = not u
    print(zz)
