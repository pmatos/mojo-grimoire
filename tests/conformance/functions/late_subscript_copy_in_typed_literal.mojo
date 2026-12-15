struct C(Copyable):
    var v: Int

    def __init__(out self):
        self.v = 5


struct R(Movable):
    var v: Int

    def __init__(out self):
        self.v = 1

    def __getitem__(self, var c: C) -> Int:
        return c.v

    def __setitem__(mut self, var c: C, v: Int):
        self.v = v


def main():
    var c = C()
    var r = R()
    var y: List[Int] = [r[c], missing]
