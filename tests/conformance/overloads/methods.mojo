struct S:
    var v: Int

    def __init__(out self):
        self.v = 0

    def m(self) -> Int:
        return 1

    def m(self, k: Int) -> Int:
        return 2

    def m(self, k: Bool) -> Int:
        return 3


def main():
    var s = S()
    print(s.m(), s.m(3), s.m(True))
