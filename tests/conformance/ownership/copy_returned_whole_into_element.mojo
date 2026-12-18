struct W(Copyable, Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("del", self.id)

struct V(Movable):
    var z: W

    def __init__(out self):
        self.z = W(10)

struct S(Movable):
    var ws: List[W]
    var v: V

    def __init__(out self):
        self.ws = [W(1)]
        self.v = V()

    def wz(ref self) -> ref [self] W:
        return self.v.z

    def wv(ref self) -> ref [self] V:
        return self.v

def main():
    var s = S()
    s.ws[0] = s.wz().copy()
    print("end", s.ws[0].id)
