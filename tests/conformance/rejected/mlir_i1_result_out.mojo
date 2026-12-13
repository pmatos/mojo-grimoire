@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self, out x: Int):
        x = 0


def main():
    print(1)
