@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(deinit t: T, k: Int) -> Int:
        return t.n + k


def main():
    var u = T(7)
    print(u.swap(2))
