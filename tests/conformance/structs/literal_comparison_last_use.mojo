# The operands of a comparison that are literals are read one after the
# other, one that calls a getter first, and what the second one read uses
# last dies before the comparison is done.
struct V(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del", self.v)


struct G(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("delg", self.n)

    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return self.n


def main():
    var a = V(1)
    print([[a.v]] == [[a.v]])
    var b = V(2)
    var c = V(3)
    print([[b.v], [c.v]] != [[c.v], [b.v]])
    var d = V(4)
    print([d.v, 4] == [4, d.v], 5)
    var e = V(5)
    var g = G(6)
    if [[e.v, 1]] == [[g[1], e.v]]:
        print("equal")
    print("end")
