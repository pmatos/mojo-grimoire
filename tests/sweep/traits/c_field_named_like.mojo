trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var f: Int


def main():
    print(1)
