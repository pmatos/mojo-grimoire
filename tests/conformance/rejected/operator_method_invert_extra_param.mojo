@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int

    def __invert__(self, k: Int) -> Int:
        return self.n + k


@fieldwise_init
struct BW(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> W:
        return W(self.n)


def main():
    var s = BW(2)
    print(not s)
