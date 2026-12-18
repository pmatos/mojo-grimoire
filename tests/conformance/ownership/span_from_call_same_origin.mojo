struct V(Movable):
    var t: String

    def __init__(out self, t: String):
        self.t = t

struct S(Movable):
    var ts: List[String]
    var v: V

    def __init__(out self):
        self.ts = [String(1), String(2)]
        self.v = V(String(3))

    def wv(ref self) -> ref [self] V:
        return self.v

    def wt(ref self) -> ref [self] String:
        return self.v.t

    def wts(ref self) -> ref [self] List[String]:
        return self.ts

def same(ref x: String) -> ref [x] String:
    return x

def main():
    var s = S()
    s.v.t += same(s.v.t)
    print(s.ts[0], s.ts[1], s.v.t)
