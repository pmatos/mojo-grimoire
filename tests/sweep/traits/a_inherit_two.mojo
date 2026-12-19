trait K:
    def f(self) -> Int:
        ...


trait L:
    def h(self) -> Bool:
        ...


trait M(K, L):
    pass


@fieldwise_init
struct S(M):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Bool:
        return False


def main():
    print(S(3).f(), S(3).h())
