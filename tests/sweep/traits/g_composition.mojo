trait K:
    def f(self) -> Int:
        ...


trait L:
    def h(self) -> Int:
        ...


@fieldwise_init
struct S(K, L):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Int:
        return 10


def g[T: K & L](x: T) -> Int:
    return x.f() + x.h()


def main():
    print(g(S(3)))
