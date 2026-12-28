struct S(Movable):
    var n: Int

    def __init__(out self):
        self.n = 1

    def g(self, var x: Array[Int, 1]) -> Array[Int, 2]:
        return [1, 2]


def main():
    var s = S()
    var c = s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([s.g([0])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])
    print(len(c))
