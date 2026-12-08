@fieldwise_init
struct C(Copyable):
    var x: Int
def g(var a: C, mut k: Int, n: Int) -> Int:
    print("g", a.x, k, n)
    return a.x + k + n
struct V(Copyable):
    var n: Int
    def __init__(out self, n: Int): self.n = n
    def __getitem__(self, mut c: C) -> Int:
        c.x += 100
        return self.n
    def __setitem__(mut self, mut c: C, v: Int): self.n = v
def main():
    var c = C(1)
    var v = V(7)
    var k = 3
    print(g(c^, k, v[c]))
