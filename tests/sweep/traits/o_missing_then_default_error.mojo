trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


trait L:
    def f(self) -> Int:
        return q


def main():
    print(1)
