@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(imm mut: T, k: Int) -> Int:
        return mut.n + k


def main():
    var u = T(7)
    print(u.swap(2))
