@fieldwise_init
struct T(Copyable):
    var n: Int

    def __neg__(self) -> Self:
        return T(-self.n)


def main():
    var t = T(1)
    print((-t).n)
