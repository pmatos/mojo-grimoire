trait K:
    def same(self, o: Self) -> Bool:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def same(self, o: S) -> Bool:
        return self.n == o.n


def main():
    var t0 = S(1)
    var t1 = S(1)
    print(t0.same(S(1)), t1.same(S(2)))
