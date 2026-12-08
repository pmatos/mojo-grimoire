struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        if n != 10:
            print("init", n)
        if n == 9:
            return S(self.n + 1)

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var s = S(9)
    print(s.n)
