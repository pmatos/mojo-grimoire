@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(var self) -> ref [self] S:
        return self


def main():
    var s = S(1)
    ref r = s^.m()
    s = S(9)
    print(r.x)
