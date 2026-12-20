trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T) -> Int:
    return q


def main():
    print(1)
