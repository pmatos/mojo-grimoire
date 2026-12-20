@fieldwise_init
struct S(Copyable):
    var n: Int

    @staticmethod
    def make(y: Int) -> Int:
        print("make")
        return y + 1


def mk() -> S:
    print("mk")
    return S(1)


def main():
    print(mk().make(4))
