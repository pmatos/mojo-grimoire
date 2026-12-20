trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def h(self, x: Q) -> Int:
        return 1


def main():
    print(1)
