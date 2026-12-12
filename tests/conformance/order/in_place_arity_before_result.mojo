@fieldwise_init
struct T(Copyable):
    var n: Int

    def __iadd__(mut self) -> Int:
        return 1


def main():
    print(1)
