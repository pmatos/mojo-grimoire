struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return i * 10 + j


def main():
    var s = S(n=5)
    print(s[j=1, i=2], s[1, j=3])
