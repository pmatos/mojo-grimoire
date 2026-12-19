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


def h[U: K](y: U) -> Int:
    return g[U](y) + 1


def main():
    print(h(S(4)))
