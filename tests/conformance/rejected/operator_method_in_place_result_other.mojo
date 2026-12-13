@fieldwise_init
struct T(Copyable):
    var n: Int

    def __imatmul__(mut self, k: Int) -> Int:
        return 1


def main():
    print(1)
