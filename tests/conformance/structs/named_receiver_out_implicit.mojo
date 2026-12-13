@fieldwise_init
struct T(Copyable):
    var n: Int

    def swap(out t: T, k: Int):
        t = T(k)


def main():
    print(1)
