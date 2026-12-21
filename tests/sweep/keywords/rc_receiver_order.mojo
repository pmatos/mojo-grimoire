def e(n: Int) -> Int:
    print("e", n)
    return n


struct Q:
    var n: Int

    def __init__(out self, n: Int):
        print("Q", n)
        self.n = n

    def m(self, a: Int, b: Int):
        print("m", self.n, a, b)


def mk(n: Int) -> Q:
    return Q(n)


def main():
    mk(9).m(b=e(2), a=e(1))
