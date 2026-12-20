trait K:
    @staticmethod
    def make() -> Int:
        return 5


struct S(K):
    pass


def g[T: K]() -> Int:
    return T.make()


def main():
    print(S.make())
    print(g[S]())
