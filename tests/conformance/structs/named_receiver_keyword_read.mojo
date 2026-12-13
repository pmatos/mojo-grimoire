@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(imm read: T, k: Int) -> Int:
        return read.n + k


def main():
    var u = T(7)
    print(u.swap(2))
