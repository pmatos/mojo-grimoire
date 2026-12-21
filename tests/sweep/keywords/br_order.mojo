def e(n: Int) -> Int:
    print("e", n)
    return n


struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return i * 10 + j


def main():
    var s = S(1)
    print(s[j=e(2), e(3)])
