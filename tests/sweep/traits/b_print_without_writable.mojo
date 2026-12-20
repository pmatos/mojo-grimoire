trait K:
    def f(self) -> Int:
        ...


def g[T: K](x: T):
    print(x)


def main():
    print(1)
