trait K:
    def f(self) -> Int:
        ...


trait L(K):
    def h(self) -> Int:
        ...


def g[T: K](x: T) -> Int:
    return x.f()


def h[U: L](y: U) -> Int:
    return g(y) + y.h()


@fieldwise_init
struct S(L):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Int:
        return 100


def main():
    print(h(S(4)))
