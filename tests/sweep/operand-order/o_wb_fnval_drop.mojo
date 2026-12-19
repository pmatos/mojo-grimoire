struct D(Copyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

struct U(Movable):
    var a: Int
    def __init__(out self):
        self.a = 1
    def __getitem__(self, k: D) -> Int:
        print("get", k.n)
        return self.a
    def __setitem__(mut self, k: D, v: Int):
        print("set", k.n, v)
        self.a = v

def inc(mut a: Int, d: D):
    a += d.n
    print("inc", a)

def main():
    var u = U()
    var k = D(3)
    var e = D(8)
    var f = inc
    f(u[k], e)
    print("end", u.a)
