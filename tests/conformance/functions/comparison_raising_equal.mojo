@fieldwise_init
struct P(Copyable, Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) raises -> Bool:
        print("called")
        return self.x == other.x


def main():
    var a = P(1)
    print(a == a, a != a, a.__eq__(a), P.__eq__(a,a))
    var xs: List[P] = [P(1), P(2)]
    print(xs.count(P(2)))
