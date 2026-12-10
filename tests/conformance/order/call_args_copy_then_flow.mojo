struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def get(self, a: Int) -> Int:
        return a

    def two(self, a: Int, b: Bool) -> Int:
        return a

    def bump(mut self, a: Int):
        self.n += a

@fieldwise_init
struct C(Copyable):
    var k: Int

    def m(self, a: Int, b: Int) -> Int:
        return a

def r(ref a: M) -> ref [a] M:
    return a

def k(var a: M) -> M:
    return a^

def f(a: Int, b: Int) -> Int:
    return a

def g(a: Int, b: Bool) -> Int:
    return a

def h(a: Int) -> Int:
    return a

def mu(mut a: Int, b: Int) -> Int:
    return b

def two_m(var a: M, var b: M) -> Int:
    return 1

def takes_c(var c: C, d: Int) -> Int:
    return d

def main():
    var p = M(1)
    var q = M(2)
    var c = C(1)
    var x = 1
    var l: List[Int] = [0]
    var zz = True
    var u: Int
    print(takes_c(c, u))
