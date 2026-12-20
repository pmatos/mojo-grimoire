trait K:
    def f(self) -> Int:
        ...

    def name(self) -> Int:
        return 0


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


@fieldwise_init
struct R(K):
    var a: Int

    def f(self) -> Int:
        return self.a * 2

    def name(self) -> Int:
        return 1


def g[T: K](x: T):
    print(x.name(), x.f())


def main():
    g(S(3))
    g[R](R(3))
    g(S(4))
