@fieldwise_init
struct T(Copyable):
    var n: Int

    def __mlir_i1__(self) -> ref [self] Int:
        return self.n


def main():
    print(1)
