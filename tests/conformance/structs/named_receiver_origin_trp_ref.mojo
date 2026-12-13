@fieldwise_init
struct T(TrivialRegisterPassable):
    var n: Int

    def swap(ref t) -> ref [t] T:
        return t


def main():
    var u = T(7)
    ref a = u.swap()
    ref b = T.swap(u)
    print(a.n, b.n)
