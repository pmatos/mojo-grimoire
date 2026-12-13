@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(var self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return True


def main():
    var a = P(1)
    var b = P(2)
    print(a == b, a != b)
    print(P(2) == P(1))
