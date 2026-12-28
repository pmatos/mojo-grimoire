struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def main():
    print(not [M(1)])
