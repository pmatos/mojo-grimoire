struct V(Movable):
    var t: String
    def __init__(out self, t: String):
        self.t = t

struct S(Movable):
    var ts: List[String]
    var v: V
    def __init__(out self, a: String, b: String):
        self.ts = [a, b]
        self.v = V(b)

    def wv(ref self) -> ref [self] V:
        return self.v

    def wt(ref self) -> ref [self] String:
        return self.v.t

def main():
    var s = S(String(1), String(2))
    ref q = s.wv()
    q.t = q.t + s.ts[0]
    print(s.ts[0], s.v.t)
