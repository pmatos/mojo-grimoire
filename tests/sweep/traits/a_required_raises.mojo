trait K:
    def f(self) raises -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    try:
        var t0 = S(5)
        print(t0.f())
    except:
        print(0)
