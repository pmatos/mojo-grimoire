@fieldwise_init
struct Q(Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x


@fieldwise_init
struct P(Equatable, Movable):
    var p: Array[Q, 2]


def main():
    var a = P([Q(1), Q(3)])
    var b = P([Q(2), Q(3)])
    print(a == b, a != b, a == a, b != b)
