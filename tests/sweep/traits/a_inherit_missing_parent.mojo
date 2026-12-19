trait K:
    def f(self) -> Int:
        ...


trait L(K):
    def h(self) -> Bool:
        ...


@fieldwise_init
struct S(L):
    var n: Int

    def h(self) -> Bool:
        return True


def main():
    var t0 = S(3)
    print(t0.h())
