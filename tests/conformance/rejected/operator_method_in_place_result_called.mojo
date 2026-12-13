@fieldwise_init
struct T(Copyable):
    var n: Int

    def __isub__(mut self, k: Int) -> Int:
        return 1


def main():
    var t = T(1)
    t -= True
