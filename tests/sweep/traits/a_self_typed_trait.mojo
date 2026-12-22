trait K:
    def f(self: K) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var s = S(4)
    print(s.f())
