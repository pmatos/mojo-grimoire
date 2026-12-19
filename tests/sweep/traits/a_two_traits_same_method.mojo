trait K:
    def f(self) -> Int:
        ...


trait L:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K, L):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    print(S(3).f())
