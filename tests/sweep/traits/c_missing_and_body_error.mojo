trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def h(self) -> Int:
        return q


def main():
    print(S(1).n)
