@fieldwise_init
struct T(Copyable, RegisterPassable):
    var n: Int

    def swap(var t: Self) -> ref [t] T:
        return t


def main():
    var u = T(7)
    print(1)
