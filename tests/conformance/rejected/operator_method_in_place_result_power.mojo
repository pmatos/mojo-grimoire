@fieldwise_init
struct T(Copyable):
    var n: Int

    def __ipow__(mut self, k: Int, modulus: Int) -> Int:
        return 1


def main():
    print(1)
