trait K:
    @staticmethod
    def f(y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, y: Int) -> Int:
        return y


def main():
    print(S(1).n)
