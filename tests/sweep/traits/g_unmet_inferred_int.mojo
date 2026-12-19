trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    var n = 4
    print(g(n))
