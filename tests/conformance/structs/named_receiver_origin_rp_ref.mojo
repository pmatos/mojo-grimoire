@fieldwise_init
struct T(Copyable, RegisterPassable):
    var n: Int

    def swap(ref t: T) -> ref [t] Int:
        return t.n


def main():
    var u = T(7)
    print(u.swap(), T.swap(u))
