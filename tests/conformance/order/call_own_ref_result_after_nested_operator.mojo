struct M(Movable):
    var f: Bool

    def __init__(out self, f: Bool):
        self.f = f

    def __bool__(self) -> Bool:
        return self.f


def same(ref x: M) -> ref [x] M:
    return x


def main():
    var m = M(True)
    var x = 1
    print(3 + (x + same(m)))
