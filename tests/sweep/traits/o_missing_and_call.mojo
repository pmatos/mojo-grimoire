trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    print(g(S(1)))
