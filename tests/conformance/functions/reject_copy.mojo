def f() -> Int:
    return 1


struct P:
    var v: Int

    def __init__(out self):
        self.v = 0

    def m(self) -> Int:
        return 2


def main():
    var g = f
    print(g.copy()())
