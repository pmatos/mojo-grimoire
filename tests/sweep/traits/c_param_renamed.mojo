trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, z: Int) -> Int:
        return z


def main():
    print(S(1).n)
