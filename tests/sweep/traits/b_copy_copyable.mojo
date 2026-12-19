trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K, Copyable):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K & Copyable](x: T) -> T:
    return x.copy()


def main():
    var t0 = g(S(2))
    print(t0.f())
