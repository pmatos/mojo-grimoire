struct C(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 5
    def __del__(deinit self):
        print("del C")

struct L(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, i: Int) -> List[Int]:
        print("get L")
        return [1]
    def __setitem__(mut self, i: Int, v: List[Int]):
        self.v = 1

struct R(Movable):
    var v: Int
    def __init__(out self):
        self.v = 0
    def __getitem__(self, var c: C) -> Int:
        print("get R")
        return c.v
    def __setitem__(mut self, var c: C, v: Int):
        self.v = 1

def main():
    var l = L()
    var r = R()
    var y: List[List[Int]] = [l[0], [r[C()]]]
    print(y)
