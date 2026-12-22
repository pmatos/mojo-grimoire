struct B:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n > 0

    def __deinit__(deinit self):
        print("del", self.n)


def f(c: Bool):
    var b = B(1 if c else 0)
    print("s")
    var k = 5 if b else 6
    print("e", k)


def main():
    f(True)
    print("--")
    f(False)
