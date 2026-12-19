trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


@fieldwise_init
struct R(K):
    var a: Int

    def f(self) -> Int:
        return self.a


def g[T: K](x: T, y: T) -> Int:
    return x.f() + y.f()


def main():
    print(g(S(1), R(2)))
