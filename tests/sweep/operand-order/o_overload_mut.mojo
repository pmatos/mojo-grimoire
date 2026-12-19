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

def g(mut x: String, y: Int):
    print("gS", x, y)

def g(mut x: Int, y: String):
    print("gI", x, y)
    x += 1

def main():
    var s = S()
    g(s[0], "a")
    print(s.a)
