@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int

    def __invert__(self) -> Int:
        print("inv", self.n)
        return self.n + 100


@fieldwise_init
struct BW(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> W:
        print("boolBW", self.n)
        return W(self.n)


def main():
    var s = BW(5)
    print(not s)
    print(not not s)
