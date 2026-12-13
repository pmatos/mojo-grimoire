@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, self: T) -> Int:
        return t.n + self.n


def main():
    var u = T(7)
    print(u.swap(T(2)))
