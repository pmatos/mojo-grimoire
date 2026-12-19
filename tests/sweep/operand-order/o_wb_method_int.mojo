struct D(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

struct Z(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        print("zget", i)
        return 0
    def __setitem__(mut self, i: Int, v: Int):
        self.a = v

struct W(Movable):
    var z: Int
    def __init__(out self):
        self.z = 0
    def inc(self, mut a: Int, d: D):
        a += d.n
        print("inc", a)

def main():
    var w = W()
    var z = Z()
    var n = 5
    var f = D(4)
    w.inc(n[z[1]], f)
    print("end", n)
