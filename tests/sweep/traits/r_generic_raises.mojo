trait K:
    def f(self) raises -> Int:
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def f(self) raises -> Int:
        if self.n < 0:
            raise "neg"
        return self.n


def g[T: K](x: T) raises -> Int:
    return x.f()


def main():
    try:
        print(g(S(2)))
        print(g(S(-1)))
    except e:
        print("caught", e)
