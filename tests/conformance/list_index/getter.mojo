@fieldwise_init
struct Reader(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get", self.n)
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v - i

    def stop(mut self) -> Int:
        self.n += 1
        print("stop", self.n)
        return 2


def main() raises:
    var r = Reader(2)
    var xs: List[Int] = [2, 3]
    print(xs.index(r[0], 0, r.stop()))
