struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

def r(ref a: M) -> ref [a] M:
    return a

def k(var a: M) -> M:
    return a^

def main():
    var p = M(1)
    var q = k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(k(r(p)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    print(q.n)
