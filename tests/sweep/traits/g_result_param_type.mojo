trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K, ImplicitlyCopyable):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K & ImplicitlyCopyable](x: T) -> T:
    return x


def main():
    print(g(S(5)).f())
