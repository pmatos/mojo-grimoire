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
    print(S(3).f(), S(3).h())
