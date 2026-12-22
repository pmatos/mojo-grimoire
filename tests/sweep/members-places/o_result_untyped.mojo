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


@fieldwise_init
struct A(Copyable):
    var n: Int

    def go(self, out r):
        r = None


def main():
    A(7).go()
    print(7)
