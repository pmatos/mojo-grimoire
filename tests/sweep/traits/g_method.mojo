trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n

    def m[T: K](self, x: T) -> Int:
        return self.n + x.f()


def main():
    print(S(1).m(S(2)))
