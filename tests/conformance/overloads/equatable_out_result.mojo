@fieldwise_init
struct P(Equatable, Movable):
    var n: Int

    def __eq__(self, other: Int, out r: Bool):
        r = self.n == other


def main():
    var a = P(1)
    var b = P(2)
    print(a == b, a != b, a == 1, 1 == a, a.__eq__(1))
