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


struct A(Sized, Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __len__(self) -> Int:
        return self.a


def main():
    print(len(A()))
    print(A().__len__())
