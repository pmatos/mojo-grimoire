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
    var t = 0
    for i in range(3):
        t += g(S(i))
    print(t)
