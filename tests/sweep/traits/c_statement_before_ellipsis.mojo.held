trait K:
    def f(self) -> Int:
        print("no")
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) -> Int:
        return self.n


def main():
    var s = S(1)
    print(s.f())
