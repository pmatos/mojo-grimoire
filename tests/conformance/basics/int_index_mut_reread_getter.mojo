struct R(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, k: Int) -> Int:
        print("rget", k)
        return 0
    def __setitem__(mut self, k: Int, v: Int):
        self.a = v

def rm(mut a: Int, mut b: Int):
    a += 1
    b += 1
    print("rm", a, b)

def main():
    var n = 5
    var r = R()
    var i = 0
    rm(n[r[i]], i)
    print(n, i)
