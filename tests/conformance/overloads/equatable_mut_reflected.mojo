@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(mut self, other: Self) -> Bool:
        return False


def main():
    var a = P(1)
    print(a == P(1), P(1) == a)
