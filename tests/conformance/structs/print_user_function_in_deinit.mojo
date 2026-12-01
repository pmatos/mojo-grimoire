def print(x: Int):
    var xs: List[Int] = [1]
    var y = xs[x]


struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print(self.n)


def main():
    var s = S(4)
