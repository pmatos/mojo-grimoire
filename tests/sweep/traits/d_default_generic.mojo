trait K:
    def v(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def v(self) -> Int:
        return self.n


def g[T: K](x: T, k: Int = 2) -> Int:
    return x.v() * k


def main():
    var s = S(3)
    print(g(s))
    print(g(s, 5))
