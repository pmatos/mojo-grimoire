trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct A(K):
    var n: Int


@fieldwise_init
struct B(K):
    var n: Int


def main():
    print(1)
