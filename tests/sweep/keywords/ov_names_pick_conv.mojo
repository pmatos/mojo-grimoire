struct C:
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        self.n = n


def f(x: C):
    print("C", x.n)


def f(a: Int):
    print("I", a)


def main():
    f(x=1)
    f(a=1)
    f(1)
