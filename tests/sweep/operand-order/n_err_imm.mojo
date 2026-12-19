struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        self.a = v


def inc(mut x: Int, y: Int):
    x += y


def f(s: S):
    inc(s[0], nope)


def main():
    var s = S()
    f(s)
