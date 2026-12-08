@fieldwise_init
struct WM(ImplicitlyCopyable):
    var n: Int

    def __invert__(mut self) -> Int:
        return self.n + 100


@fieldwise_init
struct BWM(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> WM:
        return WM(self.n)


def main():
    var s = BWM(5)
    print(not s)
