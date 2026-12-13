@fieldwise_init
struct S(Movable):
    var n: Int

    def __eq__(mut self, other: Bool) -> Bool:
        return True


def main():
    print([1] == S(2))
