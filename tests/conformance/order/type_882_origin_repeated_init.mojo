def f(r: R, x: Int) -> ref [x] Int:
    return x


struct R(Movable):
    var y: Int
    def __init__(out self, a: Int):
        self.y = 1
    def __init__(out self, b: Int):
        self.y = 0


def main():
    pass
