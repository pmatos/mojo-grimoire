trait K:
    def same(self, o: Self) -> Bool:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def same(self, o: Self) -> Bool:
        return self.n == o.n


def main():
    var t0 = S(1)
    print(t0.same(S(1)))
