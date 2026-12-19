trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self, z: Int) -> Int:
        return z


def main():
    var t0 = S(1)
    print(t0.n)
