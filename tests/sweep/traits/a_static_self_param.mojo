@fieldwise_init
struct S:
    var n: Int

    @staticmethod
    def make(self) -> Int:
        return 1


def main():
    print(S.make(S(1)))
