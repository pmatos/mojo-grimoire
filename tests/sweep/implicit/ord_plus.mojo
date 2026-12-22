def e(n: Int) -> Int:
    print("e", n)
    return n


struct A(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("aconv", n)
        self.n = n

    def __add__(self, o: Self) -> Self:
        return A(self.n + o.n)

    def __eq__(self, o: Self) -> Bool:
        return self.n == o.n

    def __iadd__(mut self, o: Self):
        self.n += o.n


def main():
    var a = A(1)
    print((a + e(2) + e(3)).n)
