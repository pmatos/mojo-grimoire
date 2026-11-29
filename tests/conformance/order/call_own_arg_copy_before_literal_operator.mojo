struct M(Movable):
    var f: Bool

    def __init__(out self, f: Bool):
        self.f = f

    def __bool__(self) -> Bool:
        return self.f


def idM(var x: M) -> M:
    return x^


def main():
    var m = M(True)
    print(3 + idM(m))
