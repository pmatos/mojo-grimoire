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


@fieldwise_init
struct Reader(Movable):
    var n: Int

    def __getitem__(self, i: Int) raises -> Int:
        print("get", self.n)
        raise Error("stop")

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v - i

    def stop(mut self) -> Int:
        self.n += 1
        print("stop", self.n)
        return 2


def main():
    var xs: List[P] = [P(1)]
    var r = Reader(2)
    try:
        print(xs.index(P(9), r[0]))
    except e:
        print("handled", e)
    print(len(xs))
