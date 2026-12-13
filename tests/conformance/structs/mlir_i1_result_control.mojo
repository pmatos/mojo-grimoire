@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_bool__(self):
        pass


def main():
    print(1)
