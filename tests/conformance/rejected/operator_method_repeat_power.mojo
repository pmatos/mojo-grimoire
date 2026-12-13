@fieldwise_init
struct T(Copyable):
    var n: Int

    def __pow__(self, a: Int):
        pass

    def __pow__(self, a: Int, b: Int, c: Int):
        pass


def main():
    print(1)
