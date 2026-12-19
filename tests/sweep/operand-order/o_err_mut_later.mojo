struct S(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        self.a = v

def g(mut x: Int, y: String):
    print(x, y)

def f(s: S):
    g(s[0], 3)

def main():
    var s = S()
    f(s)
