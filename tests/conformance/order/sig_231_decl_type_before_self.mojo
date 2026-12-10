@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def other(a: Nope):
        pass


def main():
    print(1)
