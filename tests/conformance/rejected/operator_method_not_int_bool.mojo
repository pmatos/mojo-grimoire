@fieldwise_init
struct BI(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> Int:
        return self.n


def main():
    var b: Bool = not BI(4)
    print(b)
