@fieldwise_init
struct P(Copyable, Comparable, Movable):
    var x: Int

    def __lt__(self, other: Self) raises -> Bool:
        print("called")
        return self.x < other.x


def main() raises:
    var a = P(1)
    print(a.x)
