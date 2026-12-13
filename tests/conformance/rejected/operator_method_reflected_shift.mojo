@fieldwise_init
struct T(Copyable):
    var n: Int

    def __rrshift__(self):
        pass


def main():
    print(1)
