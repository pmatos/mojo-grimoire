struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, twice: Int):
        self.n = 2 * twice

    def __init__(out self, x: Int, y: Int):
        self.n = x + y


def main():
    print(S(3).n, S(twice=3).n, S(y=1, x=3).n, S(n=8).n)
