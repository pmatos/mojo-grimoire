struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        if n == 9:
            ref r = self
            return S(r.n + 1)
        if n != 10:
            print("init", n)

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var s = S(9)
    print(s.n)
