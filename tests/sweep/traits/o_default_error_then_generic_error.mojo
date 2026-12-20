trait L:
    def f(self) -> Int:
        return q


trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T) -> Int:
    return x.n


def main():
    print(1)
