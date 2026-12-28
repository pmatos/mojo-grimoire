struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def rz(i: Int) raises -> Int:
    return i


def main():
    var a: Array[Int, 2] = [1, 2]
    print(a[a[[M(1), M(rz(1))]]])
