struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def pick(ref self, var a: M) -> ref [self] M:
        return self

def main():
    var p = M(1)
    var q = p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p.pick(p))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    print(q.n)
