struct D(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __deinit__(deinit self):
        print("del D")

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

def main():
    var d = D()         # its destructor prints "del D"
    var n = 5
    var t = S()         # its getter prints "sget" and its index, gives 0
    n[t[d.v]][0] = 3
    print(n)
