@fieldwise_init
struct T(Copyable, RegisterPassable):
    var n: Int

    def swap(mut t: Int) -> ref [t] Int:
        return t


def main():
    var u = T(7)
    print(1)
