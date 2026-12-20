trait K(Copyable):
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var s = S(2)
    var t = s.copy()
    print(t.f())
