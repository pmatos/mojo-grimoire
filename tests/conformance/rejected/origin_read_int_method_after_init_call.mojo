struct Counter(Movable):
    var n: Int

    def __init__(out self):
        var h = Helper()
        self.n = h.pick(1, 2)

    def same(self, a: Int) -> ref [a] Int:
        return a


struct Helper(Movable):
    var n: Int

    def __init__(out self):
        self.n = 1

    def pick(self, a: Int, a: Int) -> Int:
        return 1


def main():
    print(1)
