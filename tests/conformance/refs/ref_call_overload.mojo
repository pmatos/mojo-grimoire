@fieldwise_init
struct S(Movable):
    var a: Int

    def m(mut self) -> Int:
        self.a += 1
        return self.a

    def m(mut self, k: Int) -> Int:
        self.a += k
        return self.a


def f(x: Int) -> Int:
    return x


def f(mut x: S) -> ref[x] S:
    return x


def main():
    var s = S(1)
    print(f(s).m())
