struct D(Copyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __del__(deinit self):
        print("del", self.n)

@fieldwise_init
struct T(Copyable, Movable):
    var n: Int
    def __iadd__(mut self, d: D):
        print("iadd", self.n, d.n)
        self.n += d.n

struct U(Movable):
    var t: T
    def __init__(out self):
        self.t = T(1)
    def __getitem__(self, i: Int) -> T:
        print("get", i)
        return self.t.copy()
    def __setitem__(mut self, i: Int, v: T):
        print("set", i, v.n)
        self.t = v.copy()

def tinc(mut t: T, d: D):
    t.n += d.n
    print("tinc", t.n)

def main():
    var u = U()
    var d = D(5)
    u[0] += d
    print("after1")
    var e = D(7)
    tinc(u[1], e)
    print("after2")
    var f = D(9)
    u[2] += D(3)
    print("after3", f.n)
    var w = D(11)
    var i = 4
    u[i] += w
    print("end", u.t.n)
