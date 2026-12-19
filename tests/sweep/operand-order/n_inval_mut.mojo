struct U(Movable):
    var a: Int
    def __init__(out self):
        self.a = 1
    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        print("set", i, v)
        self.a = v

def rlm(mut b: List[Int], mut a: Int):
    a += 1
    b.append(9)
    print("rlm", a, len(b))

def main():
    var u = U()
    var xs: List[Int] = [0, 0]
    rlm(xs, u[xs[0]])
    print(u.a, len(xs))
