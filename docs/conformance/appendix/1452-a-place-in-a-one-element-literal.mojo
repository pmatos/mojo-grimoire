@fieldwise_init
struct R(Movable):
    var n: Int

    def __init__(out self):
        self.n = 1

    def __getitem__(self, mut i: Int) -> Int:
        i += 1
        return i

    def __setitem__(mut self, mut i: Int, v: Int):
        self.n = v


def two(a: Int, b: Int):
    print(a, b)


def main():
    var r = R()         # R declares __getitem__ and __setitem__
    var k = 1           # the getter adds one to its mut argument
    two([k], r[k])
