@fieldwise_init
struct T(Copyable):
    var n: Int

    def __truediv__(self):
        pass


def main():
    var t = T(1)
    T.__truediv__(t, zz)
