trait K:
    def f(self):
        pass


@fieldwise_init
struct S(K):
    var n: Int


def main():
    var t0 = S(1)
    t0.f()
    print(2)
