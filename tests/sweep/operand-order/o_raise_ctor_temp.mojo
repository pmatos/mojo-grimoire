struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("delT", self.n)

struct S(Movable):
    var t: T
    def __init__(out self):
        self.t = T(1)
    def __getitem__(self, i: Int) -> T:
        print("get", i)
        return self.t
    def __setitem__(mut self, i: Int, v: T):
        print("set", i, v.n)
        self.t.n = v.n

struct C(Movable):
    var k: Int
    def __init__(out self, mut t: T) raises:
        t.n += 10
        print("C", t.n)
        raise Error("x")

def boom(mut t: T) raises:
    t.n += 20
    print("boom", t.n)
    raise Error("y")

def run(mut s: S) raises:
    var c = C(s[0])
    print(c.k)

def run2(mut s: S) raises:
    var f = boom
    f(s[0])

def main():
    var s = S()
    try:
        run(s)
    except e:
        print("caught", e)
    try:
        run2(s)
    except e:
        print("caught", e)
    print("after", s.t.n)
