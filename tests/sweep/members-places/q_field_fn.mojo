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


def g(k: Int) -> Int:
    return k + 1

@fieldwise_init
struct S(Copyable):
    var f: def(Int) thin -> Int

def ms() -> S:
    return S(g)


def main():
    print(ms().f(3))
