@fieldwise_init
struct T(Copyable):
    var n: Int

    def __truediv__(self, a: Int):
        pass

    def __truediv__(self, a: Int, b: Nope):
        pass


def main():
    print(1)
