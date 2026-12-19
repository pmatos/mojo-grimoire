trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T) -> Int:
    return x.f() + 1


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    print(g(S(1)))
