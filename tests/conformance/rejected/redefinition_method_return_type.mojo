struct S:
    var v: Int

    def __init__(out self):
        self.v = 0

    def get(self, k: Int) -> Int:
        return k

    def get(self, j: Int) -> Bool:
        return j > 0


def main():
    var s = S()
    print(s.get(1))
