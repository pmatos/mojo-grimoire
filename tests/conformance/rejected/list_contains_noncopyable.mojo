@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x


def main():
    var xs: List[P] = [P(1), P(2)]
    print(xs.__contains__(P(2)))
