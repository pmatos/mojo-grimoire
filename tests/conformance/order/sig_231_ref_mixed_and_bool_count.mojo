@fieldwise_init
struct U(Copyable, Movable):
    var x: Int

    def __bool__(self) -> Bool:
        return True


@fieldwise_init
struct V(Copyable, Movable):
    var x: Int

    def __bool__(self, x: Int) -> Bool:
        return True


def main():
    var u = U(1)
    var v = V(1)
    ref r = u and v
