trait K:
    def f(self) -> Int:
        return 2

    def twice(self) -> Int:
        return self.f() * 10


@fieldwise_init
struct S(K):
    var n: Int


def main():
    print(S(4).twice())
