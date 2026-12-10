@fieldwise_init
struct C(Copyable):
    var k: Int

struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def take(mut self, var c: C):
        self.n += c.k

def rd(a: M, c: C):
    a.take(c)

def main():
    var p = M(1)
    rd(p, C(1))
