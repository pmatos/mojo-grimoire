@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(imm owned: T, k: Int) -> Int:
        return owned.n + k


def main():
    var u = T(7)
    print(u.swap(2))
