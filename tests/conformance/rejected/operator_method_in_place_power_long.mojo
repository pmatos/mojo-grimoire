@fieldwise_init
struct T(Copyable):
    var n: Int

    def __ipow__(mut self, a: Int, b: Int, c: Int) -> Int:
        return 1


def main():
    print(1)
