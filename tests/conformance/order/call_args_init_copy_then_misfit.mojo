@fieldwise_init
struct C(Copyable):
    var k: Int

struct M(Movable):
    var n: Int

    def __init__(out self, var c: C, b: Int):
        self.n = b

def main():
    var c = C(1)
    var p = M(c, True)
    print(p.n)
