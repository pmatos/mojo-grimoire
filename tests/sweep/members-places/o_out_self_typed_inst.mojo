@fieldwise_init
struct P(ImplicitlyCopyable):
    var x: Int

    def get(self) -> Int:
        return self.x

    def add(self, k: Int) -> Int:
        return self.x + k

    def inc(mut self):
        self.x += 1

    @staticmethod
    def st(k: Int) -> Int:
        return k * 2


struct A(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def m(out self: Self, n: Int):
        self = A(n)


def main():
    var a = A(1)
    print(a.m(3).n, a.n)
