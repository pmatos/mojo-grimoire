struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def pick(ref self, var a: M) -> ref [self] M:
        return self


def main():
    var l = List[M]()
    l.append(M(1))
    var p = M(1)
    var q = l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(l[0].pick(p))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    print(q.n)
