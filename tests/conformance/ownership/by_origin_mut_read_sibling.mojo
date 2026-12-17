struct W(Copyable, Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

def setw(mut x: W, y: W):
    x.id = y.id

struct V(Movable):
    var b: W
    var z: W

    def __init__(out self, i: Int):
        self.b = W(i)
        self.z = W(i + 1)

struct S(Movable):
    var a: W
    var b: W
    var v: V

    def __init__(out self):
        self.a = W(1)
        self.b = W(2)
        self.v = V(10)

    def wv(mut self) -> ref [self] V:
        return self.v

def main():
    var s = S()
    setw(s.wv().b, s.v.z)
    print(s.v.b.id)
