@fieldwise_init
struct BI(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> Int:
        print("booli", self.n)
        return self.n


def main():
    var s = BI(2)
    print((not s) + 10)
    var k = not s
    print(k * 2)
