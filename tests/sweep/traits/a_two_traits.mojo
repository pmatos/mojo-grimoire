trait K:
    def f(self) -> Int:
        ...


trait L:
    def h(self) -> Bool:
        ...


@fieldwise_init
struct S(K, L):
    var n: Int

    def f(self) -> Int:
        return self.n

    def h(self) -> Bool:
        return True


def main():
    var t0 = S(3)
    var t1 = S(3)
    print(t0.f(), t1.h())
