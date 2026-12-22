struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def mr(n: Int) -> R:
    print("mr", n)
    return R(n)


def main():
    var r = mr(5)
    print(r[0])
