struct K(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del K", self.n)

struct S(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, k: K) -> Int:
        print("sget", k.n)
        return self.a
    def __setitem__(mut self, k: K, v: Int):
        print("sset", k.n, v)
        self.a = v

struct Z(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        print("zget", i)
        return 0

def eat(mut j: Int, var k: K):
    j += 1
    print("eat", j, k.n)

def main():
    var s = S()
    var k = K(3)
    eat(s[k], k)
    print(s.a)
    var n = 5
    var z = Z()
    var u = K(0)
    eat(n[z[u.n]], u)
    print(n)
