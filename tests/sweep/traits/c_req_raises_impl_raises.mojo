trait K:
    def f(self, y: Int) raises -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, y: Int) raises -> Int:
        return y


def main():
    print(S(1).n)
