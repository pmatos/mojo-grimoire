trait K:
    def f(self) -> Int:
        ...


trait L:
    def f(self) -> Int:
        ...


def g[T: L](x: T) -> Int:
    return x.f()


def h[U: K](y: U) -> Int:
    return g(y)


def main():
    print(1)
