trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T, y: T) -> Bool:
    return x == y


def main():
    print(1)
