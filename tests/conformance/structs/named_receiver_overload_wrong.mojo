@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, k: Int) -> Int:
        return t.n + k

    def swap(b: Int, k: Bool) -> Int:
        return 1


def main():
    print(1)
