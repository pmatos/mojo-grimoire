@fieldwise_init
struct P(Comparable, Movable):
    var x: Int

    def __lt__(self, other: Self) -> Bool:
        print("lt", self.x, other.x)
        return self.x < other.x

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x


def main():
    var a = P(1)
    var b = P(2)
    print(a.__gt__(b), P.__ge__(a, b), a.__ne__(b), a.__le__(b))
