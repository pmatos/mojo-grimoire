trait K:
    def f(self) -> Int:
        ...


trait L(K):
    def h(self) -> Int:
        return self.f() + 1


@fieldwise_init
struct S(L):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var t0 = S(3)
    print(t0.h())
