@fieldwise_init
struct T(Copyable):
    var n: Int

    def __imatmul__(mut self):
        pass


def main():
    print(1)
