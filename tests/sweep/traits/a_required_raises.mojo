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
        print(S(5).f())
    except:
        print(0)
