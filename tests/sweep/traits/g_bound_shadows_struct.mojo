trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[S: K](x: S) -> Int:
    return x.f()


def main():
    print(g(S(2)))
