trait K:
    def f(self) raises -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) raises -> Int:
        return self.n


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    print(g(S(2)))
