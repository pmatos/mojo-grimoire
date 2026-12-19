trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T) -> Int:
    return x.f()


def main():
    print(g(Int(3)))
