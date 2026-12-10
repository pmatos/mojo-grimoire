@fieldwise_init
struct BI(ImplicitlyCopyable):
    var n: Int

    def __bool__(self) -> Int:
        print("booli", self.n)
        return self.n


def main():
    var s = BI(1)
    while not s:
        print("in")
        s = BI(-1)
    print("out")
