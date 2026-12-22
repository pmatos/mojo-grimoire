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
struct V(Copyable):
    var x: Int

    def __init__(out self, a: Int, b: Int):
        self.x = a + b

    def __deinit__(deinit self):
        print(self.x)


def main():
    var p = V(1, 0)
    p.__init__(2, 3)
    print(p.x)
