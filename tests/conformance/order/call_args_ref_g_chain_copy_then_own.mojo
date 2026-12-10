struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def me(ref self) -> ref [self] M:
        return self

    def pick(ref self, var a: M) -> ref [self] M:
        return self

struct H(Movable):
    var m: M

    def __init__(out self, var m: M):
        self.m = m^

def r(ref a: M) -> ref [a] M:
    return a

def g(ref o: M, var a: M) -> ref [o] M:
    return o

def k(var a: M) -> M:
    return a^

def kb(var a: M, b: Bool) -> M:
    return a^

def ki(var a: M) -> Int:
    return a.n

def ri(ref a: Int) -> ref [a] Int:
    return a

def main():
    var p = M(1)
    var h = H(M(2))
    var l = [M(3)]
    var n = 5
    var q = kb(g(p, g(p, p)), nope)
    print(q.n)
