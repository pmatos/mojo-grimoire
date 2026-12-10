struct S:
    var x: Int; var y: Int;
    pass; var z: Int
    def __init__(out self): self.x = 1; self.y = 2; self.z = 3;
    def sum(self) -> Int: return self.x + self.y + self.z;


@fieldwise_init
struct P(Copyable):
    var a: Int; var b: Int; pass


def main():
    var s = S(); print(s.x); print(s.sum())
    var p = P(1, 2); var q = p.copy(); print(q.a + q.b)
