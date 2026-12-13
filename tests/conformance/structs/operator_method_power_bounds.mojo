@fieldwise_init
struct T(Copyable):
    var n: Int

    def __pow__(self, a: Int):
        pass

    def __rpow__(self, value: Int):
        pass

    def __ipow__(mut self, value: Int, modulus: Int):
        pass


def main():
    print(1)
