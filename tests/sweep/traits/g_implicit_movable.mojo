struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


struct C(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def moved[T: Movable & Deinitable](var x: T) -> T:
    return x^


def main():
    var s = moved(S(3))
    print(s.n)
    var c = moved(C(4))
    print(c.n)
