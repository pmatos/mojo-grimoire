trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(mut self, y: Int) -> Int:
        return y


def main():
    print(S(1).n)
