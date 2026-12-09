struct S:
    var v: Int

    def __init__(out self, x: Int):
        self.v = x

    def __init__(out self, mut y: Int):
        self.v = y


def main():
    var s = S(3)
    print(s.v)
