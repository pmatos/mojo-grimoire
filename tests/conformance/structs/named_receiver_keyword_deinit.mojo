@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(imm deinit: T, k: Int) -> Int:
        return deinit.n + k


def main():
    var u = T(7)
    print(u.swap(2))
