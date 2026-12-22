struct U(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def go(mut self, mut o: U, c: Bool):
        (self if c else o).n += 5


def main():
    var u = U(1)
    var v = U(2)
    u.go(v, True)
    u.go(v, False)
    print(u.n, v.n)
