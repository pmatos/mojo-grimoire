trait K(Movable):
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def g[T: K](var x: T) -> T:
    return x^


def main():
    var t0 = g(S(2))
    print(t0.f())
