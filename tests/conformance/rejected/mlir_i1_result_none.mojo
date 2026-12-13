@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self) -> None:
        return None


def main():
    print(1)
