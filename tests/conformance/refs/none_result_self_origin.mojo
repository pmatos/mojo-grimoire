@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self) -> ref [self] None:
        pass


def main():
    print(1)
