@fieldwise_init
struct Data(Copyable, Movable):
    var T: Int
    var length: Int

    def IteratorType(self) -> Int:
        return self.length


def main():
    var xs: List[Int] = [1]
    if True:
        var xs = Data(2, 3)
        xs.T += 1
        print(xs.T, xs.length, xs.IteratorType())
    print(len(xs))
