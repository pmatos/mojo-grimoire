struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return i


def main():
    var s = S(1)
    print(s[i=2, 3])
