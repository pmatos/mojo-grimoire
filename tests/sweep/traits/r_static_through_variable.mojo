@fieldwise_init
struct S:
    var n: Int

    @staticmethod
    def make(y: Int) -> Int:
        return y + 1


def main():
    var s = S(1)
    print(s.make(4))
