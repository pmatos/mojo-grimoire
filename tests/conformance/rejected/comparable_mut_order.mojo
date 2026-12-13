@fieldwise_init
struct P(Comparable, Movable):
    var x: Int

    def __lt__(mut self, other: Self) -> Bool:
        print("lt", self.x, other.x)
        return True


def main():
    print(1)
