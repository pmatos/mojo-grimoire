@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def other(a: Int) -> ref [a] Int:
        return a


def main():
    print(1)
