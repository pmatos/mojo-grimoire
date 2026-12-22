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


struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: Slice) -> Int:
        return 1

    def __getitem__(self, i: Int) -> Int:
        return 2


def main():
    var a = A()
    print(a[4:6], a[4])
