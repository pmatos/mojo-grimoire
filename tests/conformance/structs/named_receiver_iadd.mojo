@fieldwise_init
struct T(Copyable):
    var n: Int

    def __iadd__(t: T, k: Int) -> Int:
        return t.n + k


def main():
    print(1)
