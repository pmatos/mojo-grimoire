struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("zget", i)
        return 0

    def __setitem__(mut self, i: Int, v: Int):
        self.a = v


def inc(mut x: Int, y: Int):
    print("inc", x, y)
    x += y


def main():
    var n = 3
    var z = Z()
    inc(n[z[1]][0], 5)
    print(n)
    n[z[1]][z[2]][z[3]] = 9
    print(n)
