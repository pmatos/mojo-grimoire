@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(t: Int, k: Int) -> Int:
        return 1


def main():
    var u = T(7)
    print(u.swap(2))
