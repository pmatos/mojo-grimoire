struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(mut self, i: Int) -> Int:
        self.n += i
        return self.n


def mr(n: Int) -> R:
    print("mr", n)
    return R(n)


def main():
    var r = mr(5)
    print(r[1])
