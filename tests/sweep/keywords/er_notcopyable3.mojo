struct N:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def f(var a: N, var b: N):
    pass


def main():
    var x = N(1)
    var y = N(1)
    f(b=y, a=x)
