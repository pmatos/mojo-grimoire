struct A:
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def m(self) -> Int:
        return self.v

struct B:
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def m(self) raises -> Int:
        return self.v

def main():
    var a = A(3)
    print(a.m())
