def bump(x: Int) -> Int:
    print("bump", x)
    return x + 1

struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        print("init", n)
        if n == 9:
            return S(bump(self.n))

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var s = S(9)
    print(s.n)
