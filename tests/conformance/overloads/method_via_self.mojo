struct S:
    var v: Int

    def __init__(out self):
        self.v = 3

    def get(self) -> Int:
        return self.v

    def get(self, k: Int) -> Int:
        return self.v + k

    def both(self) -> Int:
        return self.get() * 10 + self.get(1)


def main():
    var s = S()
    print(s.both())
