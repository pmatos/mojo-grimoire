@fieldwise_init
struct T(Copyable):
    var n: Int

    def __rpow__(self, a: Int, b: Int):
        pass


def main():
    print(1)
