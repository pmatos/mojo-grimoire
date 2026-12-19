struct T(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del T", self.n)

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

def eat(mut j: Int, var t: T):
    j += 1
    print("eat", j, t.n)

def main():
    var n = 5
    var u = T(0)
    eat(n[u.n], u^)
    print(n)
