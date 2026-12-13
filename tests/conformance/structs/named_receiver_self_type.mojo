@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(other: Self, k: Int) -> Int:
        return other.n + k


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, 3))
