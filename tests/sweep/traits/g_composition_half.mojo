trait K:
    def f(self) -> Int:
        ...


trait L:
    def h(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K & L](x: T) -> Int:
    return x.f()


def main():
    print(g(S(3)))
