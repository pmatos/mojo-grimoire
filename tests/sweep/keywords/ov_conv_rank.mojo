struct C:
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        self.n = n


def f(a: C, b: Int):
    print("C", a.n, b)


def f(a: Int, b: Int):
    print("I", a, b)


def main():
    f(b=1, a=2)
