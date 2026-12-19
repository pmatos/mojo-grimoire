@fieldwise_init
struct E(Copyable, Movable):
    var n: Int
    def bump(mut self):
        print("bump", self.n)
        self.n += 1
    def show(self):
        print("show", self.n)
struct L(Movable):
    var xs: List[Int]
    def __init__(out self):
        self.xs = [1, 2]
    def __getitem__(ref self, i: Int) -> ref[self] List[Int]:
        print("lget", i)
        return self.xs
struct H(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("hget", i)
        return self.e
struct U(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(self, i: Int) -> E:
        print("uget", i)
        return self.e.copy()
    def __setitem__(mut self, i: Int, v: E):
        print("uset", i, v.n)
        self.e = v.copy()
struct VE(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(self, i: Int) -> E:
        print("veget", i)
        return self.e.copy()
struct V(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        print("vget", i)
        return self.a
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
def p(x: Int) -> Int:
    print("p", x)
    return x
def g(mut x: String, y: Int):
    print("gS", x, y)
def g(mut x: Int, y: String):
    print("gI", x, y)
    x += 1
def h(x: Int):
    print("read", x)
def h(var x: Int):
    print("var", x)
def inc(mut x: Int, y: S):
    print("inc", x)
    x += 1
@fieldwise_init
struct K(Copyable, Movable):
    var n: Int
    def __deinit__(deinit self):
        print("del K", self.n)
def eat(mut x: Int, var k: K):
    print("eat", x, k.n)
    x += 1
struct KC(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del KC", self.n)
def eatc(mut x: Int, var k: KC):
    print("eatc", x, k.n)
    x += 1
struct R(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("rget", i)
        return self.a
struct RS(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("rsget", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        print("rsset", i, v)
        self.a = v
def readc(x: Int, var k: KC):
    print("readc", x, k.n)
def readr(x: Int, k: KC):
    print("readr", x, k.n)
def mutc(mut x: Int, k: KC):
    print("mutc", x, k.n)
    x += 1
struct T(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        print("tget", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        print("tset", i, v)
        self.a = v
def three(mut x: Int, y: Int, var k: KC):
    print("three", x, y, k.n)
    x += 1
def twom(mut x: Int, var k: KC, mut y: Int):
    print("twom", x, k.n, y)
    x += 1
    y += 2
def mk(n: Int) -> KC:
    print("mk", n)
    return KC(n)
def main():
    var n = 5
    var s = S()
    var t = T()
    var k = KC(0)
    three(n[s[1]], t[2], k)
    print(n)
