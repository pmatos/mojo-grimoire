struct S(Copyable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
        print("init", v)
    def __init__(out self, *, copy: Self):
        self.v = copy.v
        print("copy", self.v)
    def __deinit__(deinit self):
        print("del", self.v)
def app[F: def(Int) -> Int](f: F, a: Int) -> Int:
    return f(a)
def main():
    var s = S(5)
    var ys = [app(lambda (a: Int) {imm} -> Int: a * s.v, x) for x in range(2)]
    print("mid", ys[1])
    var t = S(6)
    var zs = [app(lambda (a: Int) {var t^} -> Int: a * t.v, x) for x in range(2)]
    print("end", zs[1])
