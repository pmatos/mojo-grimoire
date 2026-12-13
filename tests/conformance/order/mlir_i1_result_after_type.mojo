@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self) -> Unknown:
        return 1


def main():
    print(1)
