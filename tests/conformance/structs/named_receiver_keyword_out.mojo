@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(imm out: T, k: Int) -> Int:
        return out.n + k


def main():
    var u = T(7)
    print(u.swap(2))
