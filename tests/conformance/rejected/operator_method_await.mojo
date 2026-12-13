@fieldwise_init
struct T(Copyable):
    var n: Int

    def __await__(self, a: Int):
        pass


def main():
    print(1)
