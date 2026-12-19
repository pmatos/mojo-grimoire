trait K:
    def same(self, o: Self) -> Bool:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def same(self, o: S) -> Bool:
        return self.n == o.n


def main():
    print(S(1).same(S(1)), S(1).same(S(2)))
