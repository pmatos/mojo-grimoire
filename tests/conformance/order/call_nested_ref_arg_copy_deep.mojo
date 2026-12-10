struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

def g(ref o: M, var a: M) -> ref [o] M:
    return o

def k(var a: M) -> M:
    return a^

def main():
    var p = M(1)
    var q = k(g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, g(p, p)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    print(q.n)
