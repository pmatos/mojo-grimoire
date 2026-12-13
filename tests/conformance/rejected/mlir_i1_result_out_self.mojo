@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(out self, x: T):
        self = T(0)


def main():
    print(1)
