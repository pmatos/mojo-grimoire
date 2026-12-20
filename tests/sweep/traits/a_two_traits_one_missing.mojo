trait K:
    def f(self) -> Int:
        ...


trait L:
    def h(self) -> Bool:
        ...


@fieldwise_init
struct S(K, L):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var t0 = S(3)
    print(t0.f())
