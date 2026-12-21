struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def f(mut a: T, mut b: T, c: T, d: T):
    pass


def main():
    var x = T(1)
    var y = T(1)
    f(d=x, c=y, b=y, a=x)
