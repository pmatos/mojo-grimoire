@fieldwise_init
struct P(Comparable, Movable):
    var n: Int

    def __eq__(self, other: Self, out r: Bool):
        r = True

    def __lt__(self, other: Self, out r: Bool):
        r = self.n < other.n


def main():
    var a = P(1)
    var b = P(2)
    print(a == b, a != b, a < b, a >= b, b > a, b <= a)
