struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def total(p: Array[M, 2]) -> Int:
    var s = 0
    for x in p:
        s += x.n
    return s


def main():
    print(total([M(1), M(2)]))
