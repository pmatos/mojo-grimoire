@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_bool__(self):
        pass


def main():
    var x = T(1)
    x.__mlir_bool__()
    print(x.n)
