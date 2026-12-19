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
    var b: Int

    def f(self) -> Int:
        return self.a * self.b


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    print(g(S(3)), g(R(2, 5)))
