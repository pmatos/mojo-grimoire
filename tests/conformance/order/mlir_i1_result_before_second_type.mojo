@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self):
        pass

    def __mlir_i1__(self, x: Unknown):
        pass


def main():
    print(1)
