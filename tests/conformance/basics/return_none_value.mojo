def f():
    print("f")

struct S(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def bump(mut self):
        self.n += 1

    def go(mut self):
        return self.bump()

def g(c: Bool):
    if c:
        return f()
    print("no")

def h() -> None:
    var u = f()
    return u

def main():
    g(True)
    g(False)
    h()
    var s = S(4)
    s.go()
    print(s.n)
