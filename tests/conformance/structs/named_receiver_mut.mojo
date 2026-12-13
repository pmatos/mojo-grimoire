@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(mut t: T, k: Int) -> Int:
        t.n += k
        return t.n


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, 3))
