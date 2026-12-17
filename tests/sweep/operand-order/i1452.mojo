struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        return k

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def two(a: Int, b: Int):
    print(a, b)


def main():
    var r = R()
    var k = 1
    two([k], r[k])
