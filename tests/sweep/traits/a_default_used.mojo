trait K:
    def f(self) -> Int:
        return 7


@fieldwise_init
struct S(K):
    var n: Int


def main():
    print(S(3).f())
