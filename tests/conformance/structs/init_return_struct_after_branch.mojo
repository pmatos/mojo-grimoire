struct S:
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        if n > 5:
            return S(2)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var s = S(9)
    print(s.n)
