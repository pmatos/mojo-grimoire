trait K:
    def f(self) -> Int:
        ...

    def twice(self) -> Int:
        return self.f() + self.f()


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var t0 = S(4)
    print(t0.twice())
