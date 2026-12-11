@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(var self) -> ref [self] S:
        return self


def main():
    print(1)
