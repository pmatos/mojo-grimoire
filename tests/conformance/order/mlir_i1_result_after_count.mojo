@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self, x: Int, out y: Int):
        y = 0


def main():
    print(1)
