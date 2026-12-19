trait K:
    def f(self, y: Int) -> Int:
        ...


@fieldwise_init
struct A(K):
    var n: Int

    def f(self, y: Int) -> Int:
        return y


@fieldwise_init
struct B(K):
    var n: Int


def main():
    var t0 = A(1)
    print(t0.f(2))
