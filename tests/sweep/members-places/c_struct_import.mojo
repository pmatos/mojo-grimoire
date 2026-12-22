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


from std.builtin.builtin_slice import ContiguousSlice

struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: ContiguousSlice) -> Int:
        return self.a


def main():
    var a = A()
    print(a[0:1], A()[0:1])
