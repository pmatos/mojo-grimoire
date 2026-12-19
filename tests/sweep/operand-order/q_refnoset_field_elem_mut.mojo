@fieldwise_init
struct E(Copyable, Movable):
    var n: Int
    var xs: List[Int]
    def bump(mut self):
        self.n += 1

struct H(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1, [1, 2])
    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("hget", i)
        return self.e

def p(x: Int) -> Int:
    print("p", x)
    return x

def inc(mut a: Int, b: Int):
    print("inc", a, b)
    a += b

def main():
    var h = H()
    inc(h[p(0)].xs[p(1)], p(2))
    print(h.e.xs[1])
