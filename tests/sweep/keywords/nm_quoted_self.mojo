struct S(Copyable):
    var x: Int

    def __init__(out self):
        self.x = 1

    def g(self) -> `Self`:
        return self.copy()


def main():
    var s = S()
    print(s.g().x)
