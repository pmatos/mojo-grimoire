@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(out r: Int, t, k: Int):
        r = t.n + k

    def swap(q: Self, k: Bool) -> Int:
        return q.n


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, True))
