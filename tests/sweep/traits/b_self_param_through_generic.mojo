trait K:
    def same(self, o: Self) -> Bool:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def same(self, o: S) -> Bool:
        return self.n == o.n


def g[T: K](x: T, y: T) -> Bool:
    return x.same(y)


def main():
    print(g(S(1), S(1)), g(S(1), S(2)))
