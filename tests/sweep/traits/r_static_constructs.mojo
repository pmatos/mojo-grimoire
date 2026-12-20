@fieldwise_init
struct S:
    var n: Int

    @staticmethod
    def make() -> S:
        return S(3)


def main():
    var s = S.make()
    print(s.n)
