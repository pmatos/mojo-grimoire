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
    var xs: List[List[P]] = [[P(1)]]
    var ys: List[Int] = [1]
    try:
        print(xs.index([P(9), P(8)], ys.index(99)))
    except e:
        print("handled", e)
    print(len(xs))
