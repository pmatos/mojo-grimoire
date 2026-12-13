@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(ref t: T) -> ref [t] T:
        return t


def main():
    var u = T(7)
    ref a = u.swap()
    ref b = T.swap(u)
    print(a.n, b.n)
