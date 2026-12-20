trait K:
    def f(self) -> Int:
        ...


def g[T: K]():
    var x = T()


def main():
    print(1)
