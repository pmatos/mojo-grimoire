trait K:
    @staticmethod
    def make() -> Int:
        ...


struct S(K):
    @staticmethod
    def make() -> Int:
        return 9


def main():
    print(S.make())
