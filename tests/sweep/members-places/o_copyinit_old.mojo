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

    def __copyinit__(out self: Self, other: Self):
        self.n = other.n


def main():
    print(1)
