trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def c(s: S) -> Int:
    return s.n


def g[T: K](x: T) -> Int:
    return c(x)


def main():
    print(g(S(1)))
