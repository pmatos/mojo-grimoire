trait K:
    def f(self) -> Int:
        ...


trait L(K):
    def h(self) -> Int:
        ...


def g[T: L](x: T) -> Int:
    return x.h()


def h[U: K](y: U) -> Int:
    return g(y)


def main():
    print(1)
