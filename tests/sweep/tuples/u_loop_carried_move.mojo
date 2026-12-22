struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def main():
    var a = M(1)
    var b = M(2)
    for i in range(3):
        a, b = (b^, a^)
        print("in", a.n, b.n)
    print("e")
