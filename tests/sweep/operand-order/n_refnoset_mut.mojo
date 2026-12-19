struct G(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("get", i)
        return self.a

def inc(mut x: Int, y: Int):
    x += y

def main():
    var g = G()
    inc(g[0], 2)
    print(g.a)
