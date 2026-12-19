trait K:
    def f(self):
        pass


@fieldwise_init
struct S(K):
    var n: Int


def main():
    S(1).f()
    print(2)
