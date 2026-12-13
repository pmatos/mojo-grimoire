@fieldwise_init
struct S(Movable):
    var n: Int

    def __eq__(var self, other: Bool) -> Bool:
        return True


def main():
    var s = S(1)
    print([1] == s^)
