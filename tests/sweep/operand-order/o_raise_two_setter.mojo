struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("delT", self.n)

struct K(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("delK", self.n)

struct S(Movable):
    var t: T
    def __init__(out self, n: Int):
        self.t = T(n)
    def __getitem__(self, k: K) -> T:
        print("get", k.n)
        return self.t
    def __setitem__(mut self, k: K, v: T) raises:
        print("set", k.n, v.n)
        if k.n == 8:
            raise Error("s")
        self.t.n = v.n

def mk(n: Int) -> K:
    print("mk", n)
    return K(n)

def two(mut a: T, mut b: T):
    a.n += 10
    b.n += 20
    print("two", a.n, b.n)

def run(mut s: S, mut r: S) raises:
    two(s[mk(1)], r[mk(8)])

def run2(mut s: S, mut r: S) raises:
    two(s[mk(8)], r[mk(2)])

def main():
    var s = S(1)
    var r = S(2)
    try:
        run(s, r)
    except e:
        print("c1", e)
    print("mid", s.t.n, r.t.n)
    try:
        run2(s, r)
    except e:
        print("c2", e)
    print("end", s.t.n, r.t.n)
