struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def show(self):
        print(self.n)


def print(x: Int):
    var xs: List[Int] = [1]
    var y = xs[x]


def main():
    var s = S(0)
    s.show()
    s = S(7)
    s.show()
