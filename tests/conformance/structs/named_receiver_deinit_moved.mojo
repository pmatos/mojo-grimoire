@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(deinit t: T, k: Int) -> Int:
        return t.n + k


def main():
    var u = T(7)
    var v = T(8)
    print(u^.swap(2), T.swap(v^, 3))
