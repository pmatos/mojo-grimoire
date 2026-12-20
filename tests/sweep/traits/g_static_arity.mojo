struct S:
    @staticmethod
    def make(y: Int) -> Int:
        return y


def main():
    print(S.make())
