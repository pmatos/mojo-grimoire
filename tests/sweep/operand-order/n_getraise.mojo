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
        if i == 9:
            raise Error("g")
        return self.a
    def __setitem__(mut self, i: Int, v: Int) raises:
        print("set", i, v)
        self.a = v

def rd(mut a: Int, d: D):
    print("rd", a)

def main():
    var u = U()
    try:
        rd(u[9], D(1))
    except e:
        print("caught", e)
    print("end", u.a)
