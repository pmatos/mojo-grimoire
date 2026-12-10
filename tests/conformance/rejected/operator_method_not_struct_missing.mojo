@fieldwise_init
struct NW(ImplicitlyCopyable):
    var n: Int


@fieldwise_init
struct BNW(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> NW:
        return NW(self.n)


def main():
    var s = BNW(5)
    print(not s)
