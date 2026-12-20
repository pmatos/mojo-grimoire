trait L:
    def f(self) -> Int:
        return q


trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


def main():
    print(1)
