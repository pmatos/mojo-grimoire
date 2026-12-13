@fieldwise_init
struct S(Movable):
    var n: Int

    def __eq__(self, other: Bool) -> Bool:
        return other


def main():
    var s = S(1)
    print([[1]] == s)
