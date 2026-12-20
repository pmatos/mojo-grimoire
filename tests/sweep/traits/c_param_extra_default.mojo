trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, y: Int, z: Int = 0) -> Int:
        return y


def main():
    var t0 = S(1)
    print(t0.n)
