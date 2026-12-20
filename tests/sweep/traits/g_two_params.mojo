trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


trait L:
    def h(self) -> Bool:
        ...


@fieldwise_init
struct R(L):
    var b: Bool

    def h(self) -> Bool:
        return self.b


def g[T: K, U: L](x: T, y: U) -> Int:
    if y.h():
        return x.f()
    return 0


def main():
    print(g(S(3), R(True)), g(S(3), R(False)))
