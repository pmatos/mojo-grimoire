struct S:
    @staticmethod
    def make(y: Int = 4) -> Int:
        return y + 1


def main():
    print(S.make())
    print(S.make(1))
