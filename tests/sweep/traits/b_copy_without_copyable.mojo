trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K](x: T) -> Int:
    var y = x.copy()
    return y.f()


def main():
    print(g(S(2)))
