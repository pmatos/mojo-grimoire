@fieldwise_init
struct S(Copyable):
    var v: Int

    def m(self, l: List[Int]) -> Int:
        return 1

    def m(self, x: Bool) -> Int:
        return 2


def g(x: Int) -> Int:
    return x


def main():
    var s = S(1)
    print(s.m(g(True)))
