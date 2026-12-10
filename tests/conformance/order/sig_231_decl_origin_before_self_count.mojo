@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __radd__(a: Int) -> ref [a] Int:
        return a


def main():
    print(1)
