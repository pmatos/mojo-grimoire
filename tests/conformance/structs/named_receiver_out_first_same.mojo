@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(out r: T, t: T, k: Int):
        r = T(t.n + k)


def main():
    var u = T(7)
    var v = u.swap(2)
    print(v.n)
