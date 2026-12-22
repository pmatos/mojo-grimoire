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


struct S(Copyable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def one(self) -> Int:
        return self.a

    def two(self) -> Int:
        return Self.one(self) + self.one()


def main():
    print(S(2).two())
