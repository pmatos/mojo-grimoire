trait K(Deinitable):
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K](var x: T) -> Int:
    return x.f()


def main():
    print(g(S(3)))
