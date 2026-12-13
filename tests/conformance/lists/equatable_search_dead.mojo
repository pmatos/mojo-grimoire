@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x


def main():
    var xs = List[P]()
    if False:
        print(xs.count(P(2)))
    print(1)
