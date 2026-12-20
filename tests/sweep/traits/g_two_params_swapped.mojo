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
    return x.f()


def main():
    print(g(R(True), S(3)))
