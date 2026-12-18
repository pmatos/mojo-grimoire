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
    var a: W
    var b: W
    var c: W
    var v: V

    def __init__(out self):
        self.a = W(1)
        self.b = W(2)
        self.c = W(3)
        self.v = V()

    def wv(ref self) -> ref [self] V:
        return self.v

    def go(deinit self):
        print(self.c.id, self.wv().b.id)

def main():
    var s = S()
    s^.go()
