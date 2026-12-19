trait K:
    def f(self) -> Int:
        ...


def h() -> Int:
    return q


@fieldwise_init
struct S(K):
    var n: Int


def main():
    print(1)
