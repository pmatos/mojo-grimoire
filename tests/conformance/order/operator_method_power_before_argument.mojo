@fieldwise_init
struct T(Copyable):
    var n: Int

    def __pow__(self):
        pass


def main():
    var t = T(1)
    t.__pow__(zz)
