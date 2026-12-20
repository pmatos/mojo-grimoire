trait K:
    def f(self) -> Int:
        ...


trait L:
    def h(self) -> Bool:
        ...


trait M(K, L):
    pass


@fieldwise_init
struct S(M):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Bool:
        return False


def main():
    var t0 = S(3)
    var t1 = S(3)
    print(t0.f(), t1.h())
