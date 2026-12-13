@fieldwise_init
struct T(Copyable):
    var n: Int

    def __imul__(mut self, k: Int) -> ref [self] None:
        pass


def main():
    print(1)
