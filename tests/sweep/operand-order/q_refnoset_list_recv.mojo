@fieldwise_init
struct E(Copyable, Movable):
    var n: Int
    var xs: List[Int]

struct L(Movable):
    var xs: List[Int]
    def __init__(out self):
        self.xs = [1, 2]
    def __getitem__(ref self, i: Int) -> ref[self] List[Int]:
        print("lget", i)
        return self.xs

struct H(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1, [1, 2])
    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("hget", i)
        return self.e

def inc(mut a: Int, b: Int):
    a += b

def main():
    var l = L()
    l[0].append(9)
    print(len(l.xs), l.xs[2])
