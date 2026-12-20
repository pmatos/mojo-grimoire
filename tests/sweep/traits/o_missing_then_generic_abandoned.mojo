trait K:
    def f(self) -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int


def use[T: Writable](var x: T):
    print(x)


def main():
    print(1)
