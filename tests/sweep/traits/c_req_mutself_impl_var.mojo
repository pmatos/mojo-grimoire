trait K:
    def f(mut self, y: Int) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(var self, y: Int) -> Int:
        return y


def main():
    var t0 = S(1)
    print(t0.n)
