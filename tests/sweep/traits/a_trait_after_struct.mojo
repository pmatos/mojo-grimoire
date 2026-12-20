@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


trait K:
    def f(self) -> Int:
        ...


def main():
    var t0 = S(2)
    print(t0.f())
