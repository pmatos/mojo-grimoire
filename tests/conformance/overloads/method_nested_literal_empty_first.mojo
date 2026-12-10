struct S(Copyable, Movable):
    var x: Int

    def __init__(out self):
        self.x = 0

    def m(self, k: Bool) -> Int:
        return 1

    def m(self, k: List[List[Int]]) -> Int:
        return 2


def main():
    var s = S()
    print(s.m([[], [1]]))
