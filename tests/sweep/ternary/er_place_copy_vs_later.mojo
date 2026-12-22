struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def g(var t: M, n: Int):
    pass


def main():
    var c = True
    var m = M(1)
    g(m if c else m, zz)
