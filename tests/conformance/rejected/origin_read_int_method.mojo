struct Counter:
    var n: Int

    def __init__(out self):
        self.n = 1

    def other(self, a: Int) -> ref [a] Int:
        return a


def main():
    var c = Counter()
    print(c.other(3))
