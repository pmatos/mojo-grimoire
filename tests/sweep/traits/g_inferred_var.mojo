trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    var s = S(4)
    print(g(s))
    print(s.n)
