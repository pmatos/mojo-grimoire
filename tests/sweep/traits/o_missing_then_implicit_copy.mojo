trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


@fieldwise_init
struct R:
    var n: Int


def main():
    var r = R(1)
    var t = r
    print(t.n)
