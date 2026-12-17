struct W(Copyable, Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("del", self.id)

struct V(Movable):
    var ws: List[W]

    def __init__(out self):
        self.ws = [W(10)]

struct S(Movable):
    var b: W
    var c: W
    var v: V

    def __init__(out self):
        self.b = W(1)
        self.c = W(2)
        self.v = V()

    def wv(ref self) -> ref [self] V:
        return self.v

def main():
    var s = S()
    s.c = s.wv().ws[0].copy()
    print("copied")
    s.b = W(99)
    print("end", s.b.id, s.c.id)
