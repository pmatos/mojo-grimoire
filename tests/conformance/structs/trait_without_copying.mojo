struct S(Equatable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x


def main():
    var s = S(2)
    print(s.x)
