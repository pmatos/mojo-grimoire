@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(imm imm: T, k: Int) -> Int:
        return imm.n + k


def main():
    var u = T(7)
    print(u.swap(2))
