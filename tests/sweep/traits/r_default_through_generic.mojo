trait K:
    def f(self) -> Int:
        ...

    def twice(self) -> Int:
        return self.f() * 2


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K](x: T) -> Int:
    return x.twice()


def main():
    print(g(S(21)))
