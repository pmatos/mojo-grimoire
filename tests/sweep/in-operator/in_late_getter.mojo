from std.collections import Set


struct G(Copyable):
    var n: Int
    def __init__(out self): self.n = 1
    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return i
    def __setitem__(mut self, i: Int, v: Int): pass


def ss() -> Set[Int]:
    print("ss")
    return {1}


def main():
    var g = G()
    print(g[1] in ss())
