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
    var vs: List[W]

    def __init__(out self):
        self.z = W(10)
        self.vs = [W(15)]

def idv(ref x: V) -> ref [x] V:
    return x

def idvz(ref x: V) -> ref [x] W:
    return x.z

struct S(Movable):
    var ws: List[W]
    var b: W
    var c: W
    var v: V

    def __init__(out self):
        self.ws = [W(1)]
        self.b = W(2)
        self.c = W(3)
        self.v = V()

    def wv(ref self) -> ref [self] V:
        return self.v

    def wz(ref self) -> ref [self] W:
        return self.v.z

    def wb(ref self) -> ref [self] W:
        return self.v.z

    def wvs(ref self) -> ref [self] List[W]:
        return self.v.vs

def main():
    var s = S()
    s.wvs()[0] = s.c.copy()
    print("end")
