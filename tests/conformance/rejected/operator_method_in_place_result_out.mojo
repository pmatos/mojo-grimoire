@fieldwise_init
struct T(Copyable):
    var n: Int

    def __iadd__(mut self, k: Int, out r: Int):
        r = k


def main():
    print(1)
