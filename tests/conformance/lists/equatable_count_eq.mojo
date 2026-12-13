@fieldwise_init
struct P(Copyable, Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x

    def __ne__(self, other: Self) -> Bool:
        print("ne", self.x, other.x)
        return False


def main():
    var xs: List[P] = [P(1), P(2), P(1)]
    print(xs.count(P(1)))
