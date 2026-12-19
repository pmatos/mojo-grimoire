trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n

    def m[T: K](self, x: T) -> Int:
        return self.n + x.f()


def main():
    var t0 = S(1)
    print(t0.m(S(2)))
