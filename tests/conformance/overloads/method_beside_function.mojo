struct S:
    var v: Int

    def __init__(out self):
        self.v = 2

    def get(self) -> Int:
        return self.v

    def get(self, k: Int) -> Int:
        return k


def get(k: Bool) -> Int:
    return 7


def main():
    var s = S()
    print(get(True), s.get(), s.get(5))
