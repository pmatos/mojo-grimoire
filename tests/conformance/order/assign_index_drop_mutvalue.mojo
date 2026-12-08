struct D(Copyable):
    var k: Int

    def __init__(out self, k: Int):
        self.k = k

    def __deinit__(deinit self):
        print("del", self.k)


def rd(d: D) -> Int:
    return 0


def bump(mut xs: List[Int]) -> Int:
    xs.append(9)
    print("bump")
    return 7


def main():
    var d = D(1)
    var xs: List[Int] = [1, 2]
    xs[rd(d)] = bump(xs)
    print(xs[0])
