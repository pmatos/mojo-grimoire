struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def f(c: Bool, mut a: Q, mut b: Q):
    ref r = a if c else b
    r.n += 5


def main():
    var a = Q(1)
    var b = Q(2)
    f(True, a, b)
    print(a.n, b.n)
