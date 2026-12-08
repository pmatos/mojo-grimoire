struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        print("init", n)
        if n > 5:
            return make(2)

    def __deinit__(deinit self):
        print("del", self.n)


def make(n: Int) -> S:
    print("make", n)
    return S(n)


def main():
    var s = S(9)
    print(s.n)
