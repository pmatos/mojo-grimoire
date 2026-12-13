@fieldwise_init
struct T(Copyable):
    var n: Int

    def __truediv__(self, a: Int):
        pass

    def __truediv__(self, a: Int, b: Int) -> ref [a] Int:
        return 1


def main():
    print(1)
