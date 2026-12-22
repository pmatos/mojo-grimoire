struct B:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n > 0

    def __deinit__(deinit self):
        print("del", self.n)


def e(n: Int) -> Int:
    print("e", n)
    return n


def f(c: Bool):
    var k = e(5) if B(1 if c else 0) else e(6)
    print("e", k)


def main():
    f(True)
    print("--")
    f(False)
