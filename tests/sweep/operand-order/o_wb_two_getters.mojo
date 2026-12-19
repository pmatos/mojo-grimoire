struct S(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v

struct D(Movable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def __deinit__(deinit self):
        print("del D", self.v)

def p(x: Int) -> Int:
    print("p", x)
    return x

def fd(d: D) -> Int:
    print("fd", d.v)
    return 0
def inc(mut a: Int, mut b: Int):
    print("inc", a, b)
    a += b
    b += 1

def main():
    var n = 5
    var m = 6
    var t = S()
    inc(n[t[0]], m[t[0]])
    print(n, m)
