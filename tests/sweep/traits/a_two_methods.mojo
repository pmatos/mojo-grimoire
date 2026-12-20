trait K:
    def f(self) -> Int:
        ...

    def h(self) -> Bool:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def h(self) -> Bool:
        return self.n > 2

    def f(self) -> Int:
        return self.n


def main():
    var t0 = S(3)
    var t1 = S(3)
    print(t0.f(), t1.h())
