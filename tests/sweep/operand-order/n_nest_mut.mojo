struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("zget", i)
        return 0

    def __setitem__(mut self, i: Int, v: Int):
        print("zset", i, v)
        self.a = v


def inc(mut x: Int, y: Int):
    print("inc", x, y)
    x += y


def main():
    var n = 3
    var z = Z()
    inc(n[0][0], 4)
    print(n)
    inc(n[z[1]][z[2]], 5)
    print(n)
    n[z[1]][z[2]] = 9
    print(n)
    n[z[1]][z[2]] += 1
    print(n)
