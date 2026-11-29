struct M(Movable):
    var f: Bool

    def __init__(out self, f: Bool):
        self.f = f

    def __bool__(self) -> Bool:
        return self.f


def main():
    var m = M(True)
    var m2 = M(False)
    print(3 + (m and m2))
