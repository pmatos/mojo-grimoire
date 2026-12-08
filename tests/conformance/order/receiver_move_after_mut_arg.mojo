@fieldwise_init
struct C(Copyable):
    var x: Int
    def consume(var self, mut k: Int, n: Int) -> Int:
        print("cc", self.x, k, n)
        return self.x + k + n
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
    print(c^.consume(k, v[c]))
