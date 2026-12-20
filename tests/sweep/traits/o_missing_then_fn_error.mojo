trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


def h() -> Int:
    return q


def main():
    print(1)
