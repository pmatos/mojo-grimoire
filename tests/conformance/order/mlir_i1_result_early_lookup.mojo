@fieldwise_init
struct T(Copyable):
    var n: Int

    def bad(self):
        print(unknown)

    def __mlir_i1__(self):
        pass


def main():
    var x = T(1)
    x.__mlir_i1__(unknown)
