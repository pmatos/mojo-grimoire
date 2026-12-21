struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __add__(self, *, rhs: Int) -> Int:
        return self.n + rhs


def main():
    var s = S(1)
    print(s + 3)
