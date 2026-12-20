trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K](x: T) -> Int:
    return x.f()


def g(x: S) -> Int:
    return 100


def main():
    print(g(S(1)))
