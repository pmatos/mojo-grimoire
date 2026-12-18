struct W(Copyable, Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("del", self.id)

def mk(w: W) -> W:
    print("mk", w.id)
    return W(w.id + 100)

struct V(Movable):
    var b: W

    def __init__(out self):
        self.b = W(10)

struct S(Movable):
    var b: W
    var v: V

    def __init__(out self):
        self.b = W(1)
        self.v = V()

    def wv(ref self) -> ref [self] V:
        return self.v

def main():
    var s = S()
    s.wv().b = mk(s.b)
    print("end", s.b.id, s.v.b.id)
