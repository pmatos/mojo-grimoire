@fieldwise_init
struct Q(Copyable, Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x

    def __ne__(self, other: Self) -> Bool:
        print("ne", self.x, other.x)
        return False


@fieldwise_init
struct P(Equatable, Movable):
    var p: Q
    var q: Q


def main():
    var a = P(Q(1), Q(3))
    var b = P(Q(2), Q(3))
    print(a == b, a != b, a == a, b != b)
