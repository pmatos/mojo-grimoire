@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: T, k: Int, out r: Int):
        r = t.n + k


def main():
    var u = T(7)
    print(u.swap(2), T.swap(u, 3))
