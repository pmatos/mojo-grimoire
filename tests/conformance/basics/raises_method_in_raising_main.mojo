struct S(Copyable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def m(self) raises -> Int:
        return self.v

def main() raises:
    var s = S(4)
    print(s.m())
