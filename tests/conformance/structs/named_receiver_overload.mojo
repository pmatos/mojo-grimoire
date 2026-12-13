@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, k: Int) -> Int:
        return t.n + k

    def swap(self, k: Bool) -> Int:
        return self.n


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, True))
