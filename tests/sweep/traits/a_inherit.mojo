trait K:
    def f(self) -> Int:
        ...


trait L(K):
    def h(self) -> Bool:
        ...


@fieldwise_init
struct S(L):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Bool:
        return True


def main():
    print(S(3).f(), S(3).h())
