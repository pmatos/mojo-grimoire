@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def other(a: Int) -> ref [a] Int:
        return a


def main():
    var s = S(1)
    print(s.other(1))
