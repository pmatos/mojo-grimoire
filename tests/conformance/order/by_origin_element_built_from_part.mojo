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
    var z: W

    def __init__(out self):
        self.z = W(10)

struct S(Movable):
    var ws: List[W]
    var z: W
    var v: V

    def __init__(out self):
        self.ws = [W(1)]
        self.z = W(2)
        self.v = V()

    def inner(ref self) -> ref [self] V:
        return self.v

def main():
    var s = S()
    s.ws[0] = mk(s.inner().z)
    print("end", s.ws[0].id)
