@fieldwise_init
struct E(Copyable, Movable):
    var n: Int
    def bump(mut self):
        print("bump", self.n)
        self.n += 1

struct U(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(self, i: Int) -> E:
        print("get", i)
        return self.e.copy()
    def __setitem__(mut self, i: Int, v: E):
        print("set", i, v.n)
        self.e = v.copy()

struct G(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(ref self, i: Int) -> ref[self] E:
        print("gget", i)
        return self.e

struct V(Movable):
    var e: E
    def __init__(out self):
        self.e = E(1)
    def __getitem__(self, i: Int) -> E:
        print("vget", i)
        return self.e.copy()

struct L(Movable):
    var xs: List[Int]
    def __init__(out self):
        self.xs = [1]
    def __getitem__(self, i: Int) -> List[Int]:
        print("lget", i)
        return self.xs.copy()
    def __setitem__(mut self, i: Int, var v: List[Int]):
        print("lset", i, len(v))
        self.xs = v^

def main():
    var u = U()
    u[0].bump()
    print(u.e.n)
