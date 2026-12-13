@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self) -> Bool:
        return True


def main():
    print(1)
