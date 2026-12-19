trait K:
    def f(self) -> Int:
        ...


trait L(K):
    def h(self) -> Bool:
        ...


@fieldwise_init
struct S(L):
    var n: Int

    def h(self) -> Bool:
        return True


def main():
    print(S(3).h())
