@fieldwise_init
struct C(Copyable):
    var x: Int
struct V(Copyable):
    var n: Int
    def __init__(out self, n: Int): self.n = n
    def __getitem__(self, mut c: C) -> Int:
        c.x += 100
        return self.n
    def __setitem__(mut self, mut c: C, v: Int): self.n = v
def g(var a: C, var b: C) -> Int:
    return a.x + b.x
def main():
    var c = C(1)
    var v = V(7)
    print(g(c^, c^))
