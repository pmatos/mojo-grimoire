@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(out r: Int, t, self: Int):
        r = t.n + self


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, 3))
