struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def fm(var m: M, i: Int) -> Int:
    return i


def main():
    var a: Array[Int, 2] = [1, 2]
    var m = M(1)
    print(a[[m, fm(m, 1)]])
