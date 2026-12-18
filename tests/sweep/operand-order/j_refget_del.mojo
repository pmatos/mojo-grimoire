struct T(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("tget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("tset", i, v)
        self.a = v


struct D(Movable):
    var v: Int

    def __init__(out self):
        self.v = 3

    def __del__(deinit self):
        print("del D")


def main():
    var t = T()
    var d = D()
    t[0] += d.v
    print(t.a)
    var e = D()
    t[e.v] += 1
    print(t.a)
