trait K:
    def f(self, y: Int = 0) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, y: Int = 5) -> Int:
        return y + self.n


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    var t0 = S(1)
    print(g(t0))
    print(t0.f())
