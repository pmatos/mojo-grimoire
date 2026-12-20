trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K, ImplicitlyCopyable):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K & ImplicitlyCopyable](x: T) -> Int:
    var y: T = x
    return y.f()


def main():
    print(g(S(5)))
