struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def e(n: Int) -> Int:
    print("e", n)
    return n


def main():
    var i = 0
    var x = T(1)
    while (i if i < 5 else 0) < 3:
        i += 1 if i == 0 else 2
        print("i", i, x.n if i < 2 else 7)
    print("e")
