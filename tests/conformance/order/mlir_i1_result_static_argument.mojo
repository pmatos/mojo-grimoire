@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self):
        pass


def main():
    var x = T(1)
    T.__mlir_i1__(x, unknown)
