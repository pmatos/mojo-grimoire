struct T(Copyable, Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __add__(mut self, k: Int) -> Int:
        print("add", self.n, k)
        self.n += 10
        return self.n + k

struct U(Movable):
    var t: T
    def __init__(out self):
        self.t = T(1)
    def __getitem__(self, i: Int) -> T:
        print("get", i)
        return self.t.copy()
    def __setitem__(mut self, i: Int, v: T):
        print("set", i, v.n)
        self.t = v.copy()

def main():
    var u = U()
    print(u[0] + 1)
    print(u.t.n)
