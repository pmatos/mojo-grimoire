struct W(Movable):
    var q: Int

    def __init__(out self, var q: Int):
        self.q = q

    def __getitem__(mut self, i: Int) -> ref[self] Int:
        self.q += 1
        return self.q

    def __setitem__(mut self, i: Int, v: Int):
        pass

    def two(self, a: Int, b: Int) -> Int:
        return a * 10 + b


def two(a: Int, b: Int) -> Int:
    return a * 10 + b


def main():
    var w = W(1)
    print(two(w[0], w[0]))
