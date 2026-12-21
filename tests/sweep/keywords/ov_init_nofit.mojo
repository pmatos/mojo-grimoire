struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, twice: Int):
        self.n = 2 * twice


def main():
    print(S(thrice=3).n)
