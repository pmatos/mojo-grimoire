trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


def g[T: K](x: T) -> Int:
    return x.f()


@fieldwise_init
struct R:
    var n: Int


def main():
    print(g(R(1)))
