trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


@fieldwise_init
struct R:
    var n: Int

    def m(self) -> Int:
        return z


def main():
    print(1)
