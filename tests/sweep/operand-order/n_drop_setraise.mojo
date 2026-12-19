struct D(Copyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __del__(deinit self):
        print("del", self.n)

struct U(Movable):
    var a: Int
    def __init__(out self):
        self.a = 1
    def __getitem__(self, i: Int) raises -> Int:
        print("get", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int) raises:
        print("set", i, v)
        if i == 8:
            raise Error("s")
        self.a = v

def inc(mut a: Int, d: D):
    a += 1
    print("inc", a)

def main():
    var u = U()
    try:
        inc(u[8], D(2))
    except e:
        print("caught", e)
    print("end", u.a)
