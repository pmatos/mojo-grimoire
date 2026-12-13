@fieldwise_init
struct T(Copyable):
    var n: Int

    def __pow__(self, a: Int, b: Int, out r: Int):
        r = 1


def main():
    var t = T(1)
    print(t.__pow__(1, 2))
