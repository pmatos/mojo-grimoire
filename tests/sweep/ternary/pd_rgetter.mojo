struct G:
    var a: Int
    var b: Int

    def __init__(out self):
        self.a = 1
        self.b = 2

    def __getitem__(ref self, i: Int) -> ref[self.a] Int:
        return self.a


def inc(mut n: Int):
    n += 1


def f(c: Bool):
    var g = G()
    inc(g[0])
    print(g.a)
    inc(g[0] if c else g[1])


def main():
    f(True)
    print("--")
    f(False)
