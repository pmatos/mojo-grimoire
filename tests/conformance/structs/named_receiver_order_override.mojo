@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, self: Int) -> Int:
        return t.n + self

    def swap(t: T, self: Bool) -> Int:
        return t.n


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, True))
