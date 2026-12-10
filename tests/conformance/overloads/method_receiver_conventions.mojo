struct S:
    var v: Int

    def __init__(out self):
        self.v = 0

    def m(self) -> Int:
        return 1

    def m(mut self, k: Int) -> Int:
        self.v = k
        return 2


def g(s: S) -> Int:
    return s.m()


def main():
    var s = S()
    print(s.m(), s.m(5), s.v, g(s))
