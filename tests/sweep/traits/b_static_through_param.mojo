trait K:
    @staticmethod
    def make() -> Int:
        ...


struct S(K):
    @staticmethod
    def make() -> Int:
        return 9


def g[T: K]() -> Int:
    return T.make()


def main():
    print(g[S]())
