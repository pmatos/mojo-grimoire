struct S:
    var v: Int

    def __init__(out self):
        self.v = 3

    def m(self) -> Int:
        return 1

    def m(self, k: Int) -> Int:
        return 2


def take(s: S) -> Int:
    return s.m(1) + S.m(s)


def main():
    print(take(S()))
