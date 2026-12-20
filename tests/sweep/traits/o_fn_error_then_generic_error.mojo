trait K:
    def f(self) -> Int:
        ...


def h() -> Int:
    return q


def g[T: K](x: T) -> Int:
    return x.n


def main():
    print(1)
