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
def main():
    var s = S(5)
    def f() {imm} -> Int:
        var ys = [s.v + x for x in range(2)]
        return ys[1]
    print(f())
    print("end")
