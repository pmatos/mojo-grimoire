@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __add__(self, a: Int, b: Int) -> ref [a] Int:
        return a


def main():
    var u = S(1)
    print(u + 1)
