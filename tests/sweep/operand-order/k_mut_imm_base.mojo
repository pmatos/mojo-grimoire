struct S(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v
def two_mut(mut a: Int, b: Int):
    print(a, b)
    a += 1
def f(s: S):
    two_mut(s[0], 1)
def main():
    var s = S()
    f(s)
    print(s.a)
