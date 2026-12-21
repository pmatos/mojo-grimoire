struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, *, byte: Int) -> Int:
        return byte


def main():
    var s = S(1)
    print(s[byte=3])
