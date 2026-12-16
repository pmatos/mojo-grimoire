struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n
        if n == 9:
            return S(bump(self.n))

    def __deinit__(deinit self):
        print("del", self.n)


def bump(x: Int) -> Int:
    print("bump", x)
    return x + 1

def main():
    var s = S(9)        # __init__ at 9 returns S(bump(self.n))
    print(s.n)          # __init__ prints "init", __deinit__ "del"
