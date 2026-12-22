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
    var x = M(1)
    var y = M(2)
    print("s")
    var a, b = (x^, y^)
    print("e", a.n, b.n)
