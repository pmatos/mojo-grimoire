struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def f(c: Bool, a: Q, b: Q):
    ref r = a if c else b
    print(r.n)


def main():
    f(True, Q(1), Q(2))
