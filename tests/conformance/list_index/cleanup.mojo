@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.x, other.x)
        return self.x == other.x

    def __ne__(self, other: Self) -> Bool:
        print("ne", self.x, other.x)
        return False

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var ys: List[Int] = [1]
    try:
        print(xs.index(P(9), ys.index(99)))
    except e:
        print("caught", e)
    try:
        print(xs.index(P(8)))
    except e:
        print("caught", e)
