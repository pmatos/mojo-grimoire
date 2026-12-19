trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S:
    var n: Int

    def m[T: K](self, x: T) -> Int:
        return x.f()


def main():
    var t0 = S(1)
    print(t0.m(S(2)))
